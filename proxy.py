#!/usr/bin/env python3
"""
Monitor The Situation - Proxy Server
Port: 8082
"""

import http.server
import urllib.request
import urllib.error
import json
import base64
import os
import ssl
import re
import html
from html.parser import HTMLParser as _HTMLParser
import threading
import io
import time as _time
import tempfile
import traceback
from socketserver import ThreadingMixIn
import urllib.parse
from urllib.parse import urlparse, parse_qs, urljoin
import http.client
from email.utils import parsedate_to_datetime
from datetime import datetime, timezone, timedelta, date
from zoneinfo import ZoneInfo

PORT = 8082
SERVE_DIR = os.path.dirname(os.path.abspath(__file__))

def _load_carto_api_key():
    """Resolve the CARTO API key: the CARTO_API_KEY environment variable
    first (unchanged, existing behavior), then a local carto_api_key.txt
    file living next to this script as a fallback.

    Added because getting an env var into the *specific* shell that ends up
    running `python3 proxy.py` has repeatedly tripped up on this project —
    appending to ~/.zshrc (or ~/.bash_profile) only takes effect in a NEW
    shell session (a fresh terminal window/tab, or after `source`-ing that
    file); a terminal window that was already open when the profile was
    edited keeps its old (keyless) environment no matter how many times the
    proxy is restarted in it. A plain text file read fresh on every process
    start sidesteps all of that — no shell profile, no sourcing, no need to
    open a new window.

    To use it: create a file named carto_api_key.txt in this same folder
    (next to proxy.py) containing nothing but the key. Whitespace around it
    is stripped. The env var still wins if both are set, so this never
    changes behavior for a setup that already has the env var working.
    Returns (key, source) where source is 'env', 'file', or None."""
    env_key = os.environ.get("CARTO_API_KEY", "").strip()
    if env_key:
        return env_key, "env"
    try:
        key_path = os.path.join(SERVE_DIR, "carto_api_key.txt")
        with open(key_path, "r") as _f:
            file_key = _f.read().strip()
        if file_key:
            return file_key, "file"
    except (FileNotFoundError, OSError):
        pass
    return "", None

# SSL context that doesn't verify certs (for local dev)
ssl_ctx = ssl.create_default_context()
ssl_ctx.check_hostname = False
ssl_ctx.verify_mode = ssl.CERT_NONE

# Radar time-extent cache: base URL -> (fetched_at, (start_ms, end_ms))
# Tiny and short-lived — just avoids hitting NOAA's metadata endpoint on every
# single /radar-meta poll when the underlying window barely moves.
_RADAR_META_CACHE = {}

# NWS grid-office lookup cache — see _nws_points() below. Grid assignment
# for a fixed lat/lon is effectively permanent, so a long TTL is safe.
_NWS_POINTS_CACHE = {}
_NWS_POINTS_TTL = 7 * 24 * 3600

# Asset-news cache: sym -> (fetched_at_monotonic, items list)
# Short TTL just to smooth over repeat modal-opens for the same symbol and
# to keep serving the last good result for a few minutes if Yahoo hiccups.
_asset_news_cache = {}
_asset_news_cache_lock = threading.Lock()
_ASSET_NEWS_TTL = 300  # 5 minutes

# Article-preview fallback cache: url -> (fetched_at_monotonic, preview_text)
# Used when an RSS item's own <description> is blank -- see handle_article_preview
# below. An article's own text doesn't change once published, so this is cached
# generously (6h) purely to avoid re-fetching the same page across repeat news
# refreshes/other viewers hitting this same proxy for the same story.
_article_preview_cache = {}
_article_preview_cache_lock = threading.Lock()
_ARTICLE_PREVIEW_TTL = 6 * 3600

# Per-source timeouts for handle_asset_news' Yahoo-then-Google-News fallback
# chain. In the wild, a real "Yahoo just hangs" failure (as opposed to a fast
# rejection) combined with then ALSO hanging the full Google News timeout
# pushed the previous 4+3=7s worst case uncomfortably close to -- and,
# per a live report, sometimes past -- the frontend's fetch-abort budget once
# real-world DNS/TLS handshake overhead for two separate hosts is added on
# top of the nominal timeout numbers. Tightened here AND (see loadAssetNews/
# loadSrchNews in monitor.html) the frontend's own abort budget for this
# specific, non-blocking call was raised well past worst case, so the two
# no longer sit close enough to race each other at all.
_ASSET_NEWS_YAHOO_TIMEOUT = 3.5
_ASSET_NEWS_GOOGLE_TIMEOUT = 3

# Fallback display names for symbols that aren't real companies (indices,
# futures, bonds, crypto pairs) so the Google News fallback query is
# something a search engine can actually match, when the frontend didn't
# already pass a better one via ?name=. Yahoo's RSS feed is keyed by ticker
# either way, so this only affects the Google News query string.
_ASSET_NEWS_FRIENDLY_NAMES = {
    '^GSPC': 'S&P 500', '^DJI': 'Dow Jones', '^IXIC': 'Nasdaq',
    '^RUT': 'Russell 2000', '^VIX': 'VIX volatility index',
    '^TNX': '10-Year Treasury yield', '^TYX': '30-Year Treasury bond',
    '^FVX': '5-Year Treasury yield', '^IRX': '13-week Treasury bill',
    'GC=F': 'gold', 'SI=F': 'silver', 'CL=F': 'crude oil', 'NG=F': 'natural gas',
    'ES=F': 'S&P 500 futures', 'NQ=F': 'Nasdaq futures', 'YM=F': 'Dow futures',
    'BTC-USD': 'Bitcoin', 'ETH-USD': 'Ethereum',
}

# Article date cache: url -> first-seen ISO pubDate
# Prevents re-stamped podcast/feature articles from always appearing as "just now"
_article_date_cache = {}
_article_date_cache_lock = threading.Lock()
_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".article_date_cache.json")

def _load_date_cache():
    global _article_date_cache
    try:
        if os.path.exists(_CACHE_FILE):
            with open(_CACHE_FILE, "r") as _f:
                _article_date_cache = json.load(_f)
    except Exception:
        _article_date_cache = {}

def _save_date_cache():
    try:
        with open(_CACHE_FILE, "w") as _f:
            json.dump(_article_date_cache, _f)
    except Exception:
        pass

_load_date_cache()

# Cache for mempool.space's hashrate/difficulty endpoints.
#
# ROOT CAUSE of the "Failed: The operation was aborted." chart failures:
# mempool.space rate-limits per IP (undisclosed limits; repeat offenders get
# soft-banned per their API docs), and a soft-blocked/throttled connection
# does NOT time out at the socket level — it stalls while dribbling bytes.
# urllib's timeout= is PER SOCKET OPERATION, so each arriving byte resets the
# timer and resp.read() can hang for minutes. The proxy thread sat there
# while the browser's AbortController fired, hence "aborted". No timeout
# budget increase can fix that; only a hard wall-clock deadline can.
#
# Fixes applied here:
#   1. _fetch_with_deadline() bounds the TOTAL fetch time (headers + body),
#      not just per-operation gaps.
#   2. Hashrate history is daily-candle data — it is cached for hours, not
#      90 seconds, and persisted to disk so restarts keep a warm copy.
#   3. On upstream failure, a stale cached copy is served instead of an
#      error. Old hashrate history beats no hashrate history.
#   4. /hashrate-history?span= falls back to blockchain.info's hash-rate
#      chart when mempool.space stalls or errors (and serves 4y/10y, which
#      mempool.space does not offer at all).
_MEMPOOL_BASE = os.environ.get("MEMPOOL_BASE", "https://mempool.space")
_BLOCKCHAIN_BASE = os.environ.get("BLOCKCHAIN_BASE", "https://api.blockchain.info")

_mempool_cache = {}
_mempool_cache_lock = threading.Lock()
_MEMPOOL_CACHE_TTL = 90               # difficulty-adjustment freshness (seconds)
_HASHRATE_HISTORY_TTL = 6 * 3600      # daily-candle history moves on hours, not seconds
_NETWORK_HASHRATE_TTL = 120           # "current network hashrate" is a live reading — keep it fresh
_MEMPOOL_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".mempool_cache.json")
_mempool_cache_dirty = False
_mempool_cache_last_save = 0.0

def _mempool_cache_load():
    global _mempool_cache
    try:
        if os.path.exists(_MEMPOOL_CACHE_FILE):
            with open(_MEMPOOL_CACHE_FILE, "r") as f:
                raw = json.load(f)
            # Bodies (JSON text AND binary images) are stored base64-encoded
            # so the round-trip through the JSON cache file is lossless for
            # any byte sequence. Decode per-entry so one corrupted/legacy
            # entry (e.g. from before this fix) can't take down the whole
            # cache load -- it's just skipped and re-fetched live instead.
            loaded = {}
            skipped = 0
            for k, v in raw.items():
                try:
                    loaded[k] = (v[0], base64.b64decode(v[1]), v[2], v[3])
                except Exception:
                    skipped += 1
            _mempool_cache = loaded
            msg = f"[mempool cache] restored {len(_mempool_cache)} entries from disk"
            if skipped:
                msg += f" ({skipped} corrupted/unreadable entries skipped)"
            print(msg)
    except Exception as e:
        print(f"[mempool cache] disk load failed: {e}")
        _mempool_cache = {}

def _mempool_cache_save(force=False):
    global _mempool_cache_dirty, _mempool_cache_last_save
    # Throttle disk writes to at most one per 5s
    now = _time.time()
    if not force and (now - _mempool_cache_last_save) < 5:
        return
    try:
        with _mempool_cache_lock:
            # base64 round-trips ANY bytes losslessly (unlike utf-8 decode,
            # which silently corrupts binary data like PNG bytes -- see the
            # module-level comment above _mempool_cache_load).
            raw = {k: [v[0], base64.b64encode(v[1]).decode("ascii"), v[2], v[3]] for k, v in _mempool_cache.items()}
            _mempool_cache_dirty = False
            _mempool_cache_last_save = now
        with open(_MEMPOOL_CACHE_FILE, "w") as f:
            json.dump(raw, f)
    except Exception:
        pass

_mempool_cache_load()

def _mempool_cache_get(url, ttl=_MEMPOOL_CACHE_TTL):
    """Fresh entry only."""
    with _mempool_cache_lock:
        entry = _mempool_cache.get(url)
        if entry and (_time.time() - entry[0]) < ttl:
            return entry[1], entry[2], entry[3]
    return None

def _mempool_cache_get_stale(url):
    """Any age — used when every live source failed. Stale data beats an error."""
    with _mempool_cache_lock:
        entry = _mempool_cache.get(url)
        if entry:
            return entry[1], entry[2], entry[3]
    return None

def _mempool_cache_set(url, data, content_type, source="mempool.space"):
    global _mempool_cache_dirty
    with _mempool_cache_lock:
        _mempool_cache[url] = (_time.time(), data, content_type, source)
        _mempool_cache_dirty = True
        # Prune occasionally so this can't grow unbounded
        if len(_mempool_cache) > 200:
            oldest = sorted(_mempool_cache.items(), key=lambda kv: kv[1][0])[:100]
            for k, _ in oldest:
                del _mempool_cache[k]
    _mempool_cache_save()

def _fetch_with_deadline(req, ctx, per_op_timeout, deadline_s):
    """
    urlopen + full body read, bounded by a HARD wall-clock deadline.

    urllib's timeout= only bounds each individual socket operation (connect,
    each recv). A stalled upstream that sends one byte every few seconds —
    which is what throttling/soft-blocking looks like — resets that timer
    indefinitely, so resp.read() never returns and no exception ever fires.
    Running the whole exchange in a daemon thread and joining it with a
    deadline guarantees the caller gets control back. The abandoned thread
    is a daemon and dies with the process; its socket is reclaimed by the OS
    when the far end finally closes.
    """
    box = {}
    def _work():
        try:
            with urllib.request.urlopen(req, context=ctx, timeout=per_op_timeout) as resp:
                box['data'] = resp.read()
                box['ct'] = resp.headers.get("Content-Type", "application/json")
        except Exception as e:
            box['err'] = e
    t = threading.Thread(target=_work, daemon=True)
    t.start()
    t.join(deadline_s)
    if t.is_alive():
        raise TimeoutError(f"upstream stalled: no complete response within {deadline_s}s")
    if 'err' in box:
        raise box['err']
    return box['data'], box['ct']

# Timeframes the hashrate chart can request, in seconds of history.
_HASHRATE_WINDOWS = {
    '24h': 86400, '1w': 604800, '1m': 2592000, '3m': 7776000, '6m': 15552000,
    '1y': 31536000, '2y': 63072000, '3y': 94608000, '4y': 126144000, '10y': 315360000,
}
# mempool.space natively serves at most 3y; 4y/10y go straight to the fallback.
_MEMPOOL_SPANS = {'24h', '1w', '1m', '3m', '6m', '1y', '2y', '3y'}
# blockchain.info charts API timespans (verified live), smallest-first.
_BLOCKCHAIN_TIMESPANS = [
    (2592000, '30days'), (7776000, '90days'), (15552000, '180days'),
    (31536000, '1year'), (63072000, '2years'), (126144000, '4years'), (315360000, '10years'),
]

ALLOWED_ORIGINS = [
    "finance.yahoo.com",
    "query1.finance.yahoo.com",
    "query2.finance.yahoo.com",
    "feeds.finance.yahoo.com",
    "api.coingecko.com",
    "rss.cnn.com",
    "feeds.bbci.co.uk",
    "feeds.reuters.com",
    "rss.nytimes.com",
    "mempool.space",
    "geocoding-api.open-meteo.com",
    "api.open-meteo.com",
    "feeds.finance.yahoo.com",
    "api.blockchair.com",
    "blockchain.info",
    "blockstream.info",
    # New sources
    "therage.co",
    "www.therage.co",
    "wsj.com",
    "www.wsj.com",
    "feeds.wsj.com",
    "bloomberg.com",
    "www.bloomberg.com",
    "cnbc.com",
    "www.cnbc.com",
    "search.cnbc.com",
    "reuters.com",
    "www.reuters.com",
    "seekingalpha.com",
    "www.seekingalpha.com",
    "apnews.com",
    "www.apnews.com",
    "bleacherreport.com",
    "www.bleacherreport.com",
    "cbssports.com",
    "www.cbssports.com",
    "benzinga.com",
    "www.benzinga.com",
    "sportingnews.com",
    "www.sportingnews.com",
    "washingtonpost.com",
    "feeds.washingtonpost.com",
    "aljazeera.com",
    "www.aljazeera.com",
    "zerohedge.com",
    "www.zerohedge.com",
    "cms.zerohedge.com",
    "feeds.feedburner.com",
    "api.foxsports.com",
    "foxsports.com",
    "www.foxsports.com",
]


# ── HRRR future radar frames (NOAA's short-term weather MODEL — a genuine
# physics-based forecast, not pixel-extrapolation) ──
#
# Pure pixel-advection nowcasting (sliding existing radar echoes along
# their current motion vector) only stays physically meaningful for
# roughly 30-60 minutes — it can't predict storms forming, dissipating, or
# changing direction. A "couple hours" forecast needs an actual model.
# HRRR (High-Resolution Rapid Refresh) is NOAA's free, no-key, hourly-
# updated, radar-assimilated 3km model, and — importantly — it natively
# outputs a field called REFC (Composite Reflectivity, in dBZ): the SAME
# physical quantity and units as the live MRMS radar this app already
# shows, so future frames can share the live frames' color language
# instead of needing a visually different bolt-on.
#
# Fetched via NOAA's NOMADS "grib-filter" CGI endpoint, which subsets a
# single field + region server-side — this avoids downloading a full
# multi-hundred-MB model file just to get one small field for one small
# area. NOMADS asks that requests be paced (a short pause between them),
# respected below.
#
# HONESTLY UNVERIFIED (no network, no pygrib in this sandbox — the same
# category of limitation already flagged for the pysteps nowcasting work
# earlier in this project): the exact sub-hourly file naming convention
# (wrfsubhf{NN}.grib2 is a well-informed best guess, not confirmed against
# a live NOMADS directory listing) and the real publish latency after a
# run's nominal init hour. Both fail SAFELY though — a bad sub-hourly guess
# just degrades to hourly-only steps (see _fetch_hrrr_grib_messages'
# caller), and a bad latency guess just means _hrrr_candidate_runs tries a
# few more hours back until one actually works. First live run is the real
# check; if the sub-hourly step is silently missing from the frame list,
# that file-naming guess is the first thing to inspect.
try:
    import numpy as _hrrr_np
    _HRRR_NUMPY_OK = True
except Exception:
    _HRRR_NUMPY_OK = False

try:
    import pygrib as _pygrib
    _HRRR_PYGRIB_OK = True
except Exception:
    _HRRR_PYGRIB_OK = False

HRRR_AVAILABLE = _HRRR_NUMPY_OK and _HRRR_PYGRIB_OK

import tempfile as _tempfile

_HRRR_2D_FILTER_URL = "https://nomads.ncep.noaa.gov/cgi-bin/filter_hrrr_2d.pl"
_HRRR_SUB_FILTER_URL = "https://nomads.ncep.noaa.gov/cgi-bin/filter_hrrr_sub.pl"
_HRRR_HEADERS = {"User-Agent": "personal-dashboard contact@example.com", "Accept": "*/*"}
# Conservative guess at how long after a run's nominal init hour NCEP has
# actually finished publishing its surface fields. If the freshest guessed
# run is consistently unavailable on a live check, widen this first.
_HRRR_PUBLISH_LATENCY_MIN = 80
_HRRR_MAX_RUN_LOOKBACK = 3   # try up to this many hours further back if the
                             # freshest guess isn't actually published yet
_HRRR_NOMADS_PAUSE_S = 1.5   # NOMADS asks callers to pace requests


def _hrrr_candidate_runs(now_dt=None):
    """Ordered list (newest first) of candidate HRRR run init datetimes to
    try, most-likely-already-published first."""
    now_dt = now_dt or datetime.now(timezone.utc)
    guess = (now_dt - timedelta(minutes=_HRRR_PUBLISH_LATENCY_MIN)).replace(minute=0, second=0, microsecond=0)
    return [guess - timedelta(hours=i) for i in range(_HRRR_MAX_RUN_LOOKBACK + 1)]


def _hrrr_future_targets(run_dt, now_dt=None, total_minutes=180):
    """Ordered list of {'valid_dt','elapsed_min','forecast_hour','subhourly'}
    describing which HRRR outputs to fetch for one run: 15-min steps for
    the portion of the first forecast hour that's still ahead of `now_dt`,
    hourly beyond that, up to total_minutes past now_dt. Every HRRR output
    step is some whole multiple of 15 minutes after run_dt (sub-hourly:
    0/15/30/45/60, hourly beyond: 60/120/180/...); candidates before
    `now_dt` are skipped, which is what naturally makes the returned list
    start close to "now" even though run_dt itself is roughly
    `_HRRR_PUBLISH_LATENCY_MIN` minutes in the past."""
    now_dt = now_dt or datetime.now(timezone.utc)
    end_dt = now_dt + timedelta(minutes=total_minutes)
    out = []
    elapsed = 0
    while True:
        valid_dt = run_dt + timedelta(minutes=elapsed)
        if valid_dt > end_dt:
            break
        if valid_dt >= now_dt:
            out.append({
                'valid_dt': valid_dt,
                'elapsed_min': elapsed,
                'forecast_hour': elapsed // 60,
                'subhourly': elapsed <= 60 and elapsed % 60 != 0,
            })
        elapsed += 15 if elapsed < 60 else 60
    return out


def _hrrr_run_dir(run_dt):
    return f"/hrrr.{run_dt.strftime('%Y%m%d')}/conus"


def _hrrr_2d_url(run_dt, forecast_hour, bbox):
    lon_min, lat_min, lon_max, lat_max = bbox
    return (f"{_HRRR_2D_FILTER_URL}?dir={_hrrr_run_dir(run_dt)}"
            f"&file=hrrr.t{run_dt.strftime('%H')}z.wrfsfcf{forecast_hour:02d}.grib2"
            f"&var_REFC=on&subregion="
            f"&toplat={lat_max}&bottomlat={lat_min}&leftlon={lon_min}&rightlon={lon_max}")


def _hrrr_sub_url(run_dt, forecast_hour, bbox):
    lon_min, lat_min, lon_max, lat_max = bbox
    return (f"{_HRRR_SUB_FILTER_URL}?dir={_hrrr_run_dir(run_dt)}"
            f"&file=hrrr.t{run_dt.strftime('%H')}z.wrfsubhf{forecast_hour:02d}.grib2"
            f"&var_REFC=on&subregion="
            f"&toplat={lat_max}&bottomlat={lat_min}&leftlon={lon_min}&rightlon={lon_max}")


def _fetch_hrrr_grib_messages(url):
    """Fetch a NOMADS grib-filter response and return pygrib message
    objects from it. Writes to a temp file since pygrib needs a real
    filesystem path, not bytes."""
    req = urllib.request.Request(url, headers=_HRRR_HEADERS)
    data, _ct = _fetch_with_deadline(req, ssl_ctx, 12, 25)
    if not data or len(data) < 50:
        raise ValueError("empty HRRR grib response")
    fd, path = _tempfile.mkstemp(suffix=".grib2")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        grbs = _pygrib.open(path)
        messages = list(grbs)
        grbs.close()
        return messages
    finally:
        try:
            os.remove(path)
        except OSError:
            pass


def _hrrr_pick_message_by_time(messages, valid_dt):
    """Match a specific sub-hourly message by its OWN reported valid time
    rather than assuming message order/index — the sub-hourly file's
    internal structure is the single least-certain part of this
    integration, so trust pygrib's own per-message metadata over a
    positional guess."""
    for msg in messages:
        try:
            msg_valid = msg.validDate
            if msg_valid.tzinfo is None:
                msg_valid = msg_valid.replace(tzinfo=timezone.utc)
            if abs((msg_valid - valid_dt).total_seconds()) < 60:
                return msg
        except Exception:
            continue
    return None


# NWS-style composite reflectivity color scale (dBZ -> RGB), approximating
# the standard scale NOAA's own MRMS renderer uses, so a future HRRR frame
# doesn't look like a visually different product from the live frames
# right before it in the same loop.
_HRRR_DBZ_RAMP = [
    (5, (100, 180, 255)),
    (15, (60, 140, 255)),
    (25, (60, 200, 90)),
    (35, (250, 230, 60)),
    (45, (250, 150, 40)),
    (55, (230, 50, 50)),
    (65, (200, 40, 180)),
    (75, (255, 255, 255)),
]


def _hrrr_dbz_to_rgba(arr):
    """arr: 2D numpy array (or masked array) of dBZ values. Returns an
    (H,W,4) uint8 RGBA array — masked/NaN/below-first-threshold pixels are
    fully transparent, same "unknown is not the same as clear" reasoning
    used for the nowcast NaN-edge handling elsewhere in this project."""
    filled = _hrrr_np.ma.filled(arr, _hrrr_np.nan) if _hrrr_np.ma.isMaskedArray(arr) else _hrrr_np.asarray(arr, dtype='float64')
    h, w = filled.shape
    out = _hrrr_np.zeros((h, w, 4), dtype=_hrrr_np.uint8)
    valid = ~_hrrr_np.isnan(filled)
    below_first = valid & (filled < _HRRR_DBZ_RAMP[0][0])
    out[~valid | below_first, 3] = 0
    for i, (thresh, (r, g, b)) in enumerate(_HRRR_DBZ_RAMP):
        hi = _HRRR_DBZ_RAMP[i + 1][0] if i + 1 < len(_HRRR_DBZ_RAMP) else float('inf')
        band = valid & (filled >= thresh) & (filled < hi)
        out[band, 0] = r
        out[band, 1] = g
        out[band, 2] = b
        out[band, 3] = 200
    return out


_HRRR_CACHE = {}
_HRRR_CACHE_LOCK = threading.Lock()
_HRRR_COMPUTE_LOCKS = {}
_HRRR_CACHE_TTL = 70 * 60  # a bit past HRRR's own ~hourly update cadence


def _hrrr_compute_lock(key):
    with _HRRR_CACHE_LOCK:
        lk = _HRRR_COMPUTE_LOCKS.get(key)
        if lk is None:
            lk = threading.Lock()
            _HRRR_COMPUTE_LOCKS[key] = lk
        return lk


def _hrrr_cache_get(key, ttl=_HRRR_CACHE_TTL):
    with _HRRR_CACHE_LOCK:
        entry = _HRRR_CACHE.get(key)
        if entry and (_time.time() - entry[0]) < ttl:
            return entry[1]
    return None


def _hrrr_cache_set(key, value):
    with _HRRR_CACHE_LOCK:
        _HRRR_CACHE[key] = (_time.time(), value)
        if len(_HRRR_CACHE) > 30:
            oldest = sorted(_HRRR_CACHE.items(), key=lambda kv: kv[1][0])[:15]
            for k, _ in oldest:
                del _HRRR_CACHE[k]


# ── Bitchat's real geo-relay directory (v2.9.80) ────────────────────────────
#
# Added after confirming, by reading bitchat's own open-source client
# (permissionlesstech/bitchat, GeoRelayDirectory.swift), that it does NOT use
# a small fixed relay list for geohash location channels at all — it
# downloads a dataset of ~440 relay hosts with approximate GPS locations from
# this exact same URL below, and for any geohash picks the 5 relays
# geographically closest to that geohash's decoded center (haversine
# distance, ties broken by hostname so every device agrees on the same 5 —
# see GeoRelayDirectory.swift's own closestRelays(toGeohash:count:)). This is
# the real, confirmed reason a browser dashboard using a small fixed relay
# set and a real bitchat client in "the same" geohash room can end up on
# completely disjoint relays and never see each other's messages: this
# endpoint lets monitor.html replicate bitchat's own algorithm exactly,
# against bitchat's own canonical data, instead of guessing at a fixed list.
_GEORELAYS_SOURCE_URL = "https://raw.githubusercontent.com/permissionlesstech/bitchat/refs/heads/main/relays/online_relays_gps.csv"
_GEORELAYS_CACHE = {"entries": None, "ts": 0.0}
_GEORELAYS_CACHE_LOCK = threading.Lock()
_GEORELAYS_CACHE_TTL = 6 * 3600  # this dataset changes rarely (bitchat's own client only re-fetches every several hours) — avoids every browser tab/user re-hitting GitHub on every geohash-channel connect


def _parse_georelays_csv(csv_text):
    """Parses the fixed 3-column 'host,lat,lon' format bitchat's own client
    expects (see GeoRelayDirectory.swift's validatedEntries). A malformed row
    is simply skipped rather than rejecting the whole dataset — unlike
    bitchat's own strict all-or-nothing client-side validator, this is a
    read-only mirror with no security properties riding on it, so graceful
    degradation (skip bad rows, keep good ones) is the more useful behavior
    for a dashboard than an all-or-nothing reject."""
    entries = []
    for line in csv_text.splitlines():
        line = line.strip()
        if not line:
            continue
        parts = [p.strip() for p in line.split(',')]
        if len(parts) != 3:
            continue
        host, lat_s, lon_s = parts
        try:
            lat = float(lat_s)
            lon = float(lon_s)
        except ValueError:
            continue  # also naturally skips the header row ("Latitude"/"Longitude" don't parse as floats)
        if not host or not (-90.0 <= lat <= 90.0) or not (-180.0 <= lon <= 180.0):
            continue
        entries.append({"host": host, "lat": lat, "lon": lon})
    return entries


def _georelays_cache_get():
    with _GEORELAYS_CACHE_LOCK:
        entries = _GEORELAYS_CACHE.get("entries")
        if entries and (_time.time() - _GEORELAYS_CACHE["ts"]) < _GEORELAYS_CACHE_TTL:
            return entries
    return None


def _georelays_cache_get_stale():
    """Same as above but ignores the TTL — used only as a last-resort fallback
    on a live fetch failure, so a transient GitHub hiccup doesn't take down
    the whole feature if we already have a (possibly slightly old) copy."""
    with _GEORELAYS_CACHE_LOCK:
        return _GEORELAYS_CACHE.get("entries")


def _georelays_cache_set(entries):
    with _GEORELAYS_CACHE_LOCK:
        _GEORELAYS_CACHE["entries"] = entries
        _GEORELAYS_CACHE["ts"] = _time.time()


def _compute_hrrr_future(lat, lon, w, h, total_minutes=180):
    """Find the freshest published HRRR run, fetch REFC for each target
    valid time, and render each to a color-mapped PNG at the requested
    size. Returns {'run_init_ms', 'frames': [{'valid_ms','png'}, ...]}."""
    if not HRRR_AVAILABLE:
        raise RuntimeError("HRRR dependencies (pygrib/numpy) not installed")
    from PIL import Image
    bbox = ProxyHandler._radar_bbox(lat, lon, w, h)
    now_dt = datetime.now(timezone.utc)

    last_err = None
    for run_dt in _hrrr_candidate_runs(now_dt):
        try:
            targets = _hrrr_future_targets(run_dt, now_dt, total_minutes)
            if not targets:
                continue
            frames = []
            subh_cache = {}  # multiple 15-min targets share ONE sub-hourly file
            for tgt in targets:
                if tgt['subhourly']:
                    fh = tgt['forecast_hour']
                    if fh not in subh_cache:
                        subh_cache[fh] = _fetch_hrrr_grib_messages(_hrrr_sub_url(run_dt, fh, bbox))
                        _time.sleep(_HRRR_NOMADS_PAUSE_S)
                    msg = _hrrr_pick_message_by_time(subh_cache[fh], tgt['valid_dt'])
                else:
                    messages = _fetch_hrrr_grib_messages(_hrrr_2d_url(run_dt, tgt['forecast_hour'], bbox))
                    _time.sleep(_HRRR_NOMADS_PAUSE_S)
                    msg = messages[0] if messages else None
                if msg is None:
                    continue
                rgba = _hrrr_dbz_to_rgba(msg.values)
                img = Image.fromarray(rgba, mode="RGBA").resize((w, h), Image.LANCZOS)
                buf = io.BytesIO()
                img.save(buf, format="PNG")
                frames.append({'valid_ms': int(tgt['valid_dt'].timestamp() * 1000), 'png': buf.getvalue()})
            if frames:
                return {'run_init_ms': int(run_dt.timestamp() * 1000), 'frames': frames}
            last_err = RuntimeError("no frames could be parsed for this run")
        except Exception as e:
            last_err = e
            print(f"[hrrr] run {run_dt.isoformat()} failed: {e}", flush=True)
            continue
    raise last_err or RuntimeError("no HRRR run available")


# ═══════════════════════════════════════════════════════
#  NYSE HOLIDAY CALENDAR (server-side port of monitor.html's
#  isNyseTradingDay/_nyseHolidaysForYear, kept in sync deliberately)
# ═══════════════════════════════════════════════════════
# BUG FIX (2026-09-07): handle_futures_price's wall-clock ET session check
# only ever tested day-of-week (Mon-Fri) — it had NO concept of a NYSE
# holiday. On a market holiday that falls on a weekday (e.g. Labor Day,
# a Monday), clock_regular evaluated to True purely from the weekday+
# time-of-day check, and — because the REGULAR-session guard below combines
# it with Yahoo's own market_state via OR — this could force the REGULAR
# branch even when the actual exchange was closed all day, dropping the
# PRE/POST/FUT badge entirely and showing the dashboard as if the market
# were open. monitor.html's client-side isNyseTradingDay/_nyseHolidaysForYear
# already solved exactly this for the client's own cold-start wall-clock
# fallback (see the "SESSION BADGE (holiday-aware PRE / POST...)" block) —
# this is the same calendar/logic, ported to Python, now applied on the
# SERVER side where the actual REGULAR/PRE/POST/CLOSED decision is made.
def _nyse_easter_sunday(year):
    """Anonymous Gregorian / Meeus algorithm — returns a date."""
    a = year % 19
    b = year // 100
    c = year % 100
    d = b // 4
    e = b % 4
    f = (b + 8) // 25
    g = (b - f + 1) // 3
    h = (19 * a + b - d - g + 15) % 30
    i = c // 4
    k = c % 4
    l = (32 + 2 * e + 2 * i - h - k) % 7
    m = (a + 11 * h + 22 * l) // 451
    month = (h + l - 7 * m + 114) // 31
    day = ((h + l - 7 * m + 114) % 31) + 1
    return date(year, month, day)


def _nyse_nth_weekday(year, month, weekday, n):
    """nth occurrence (1-indexed) of `weekday` (Mon=0..Sun=6) in `month`."""
    d = date(year, month, 1)
    count = 0
    while True:
        if d.weekday() == weekday:
            count += 1
            if count == n:
                return d
        d = d + timedelta(days=1)


def _nyse_last_weekday(year, month, weekday):
    """Last occurrence of `weekday` (Mon=0..Sun=6) in `month`."""
    if month == 12:
        d = date(year + 1, 1, 1) - timedelta(days=1)
    else:
        d = date(year, month + 1, 1) - timedelta(days=1)
    while d.weekday() != weekday:
        d = d - timedelta(days=1)
    return d


def _nyse_observed(year, month, day):
    """NYSE observance: Saturday -> preceding Friday, Sunday -> following Monday."""
    d = date(year, month, day)
    dow = d.weekday()  # Mon=0 ... Sun=6
    if dow == 5:    # Saturday
        d = d - timedelta(days=1)
    elif dow == 6:  # Sunday
        d = d + timedelta(days=1)
    return d


_nyse_holiday_cache = {}


def _nyse_holidays_for_year(year):
    if year in _nyse_holiday_cache:
        return _nyse_holiday_cache[year]
    days = set()
    days.add(_nyse_observed(year, 1, 1))            # New Year's Day
    days.add(_nyse_nth_weekday(year, 1, 0, 3))       # MLK Day (3rd Mon Jan)
    days.add(_nyse_nth_weekday(year, 2, 0, 3))       # Presidents Day (3rd Mon Feb)
    easter = _nyse_easter_sunday(year)
    days.add(easter - timedelta(days=2))             # Good Friday
    days.add(_nyse_last_weekday(year, 5, 0))         # Memorial Day (last Mon May)
    days.add(_nyse_observed(year, 6, 19))            # Juneteenth
    days.add(_nyse_observed(year, 7, 4))             # Independence Day
    days.add(_nyse_nth_weekday(year, 9, 0, 1))       # Labor Day (1st Mon Sept)
    days.add(_nyse_nth_weekday(year, 11, 3, 4))      # Thanksgiving (4th Thu Nov)
    days.add(_nyse_observed(year, 12, 25))           # Christmas
    _nyse_holiday_cache[year] = days
    return days
# NOTE: same known gap as monitor.html's isNyseTradingDay — this does not
# account for NYSE half-days (1pm early close on the day before July 4th,
# the day after Thanksgiving, and Christmas Eve). On those three days the
# badge will show live/REGULAR until 4pm even though the exchange actually
# closed at 1pm. Low-impact enough to leave as a known gap, matching the
# client-side calendar's own documented limitation.


def _is_nyse_trading_day(d):
    """d: a datetime.date (ET wall-clock calendar date)."""
    if d.weekday() >= 5:  # Sat/Sun
        return False
    return d not in _nyse_holidays_for_year(d.year)


# 23/5 TRADING (Nasdaq + NYSE Arca, live since Sun 2026-12-06 9:00pm ET).
# Exchange sessions in ET: NIGHT 21:00-04:00, PRE 04:00-09:30, REGULAR
# 09:30-16:00, POST 16:00-20:00, then a one-hour maintenance pause 20:00-21:00
# (tagged POST). The trading week runs Sun 9pm -> Fri 8pm, so a night session
# only exists when the NEXT calendar day is a trading day (Sun-Thu nights).
# Pure function of the ET wall-clock so it can be unit-tested in isolation.
def _session_clock(now_et):
    """now_et: ET wall-clock datetime. Returns dict of booleans
    regular/pre/post/night/trading_day for the exchange session `now_et` is in."""
    from datetime import timedelta as _td
    hm = now_et.hour * 60 + now_et.minute
    today = _is_nyse_trading_day(now_et.date())
    tomorrow = _is_nyse_trading_day(now_et.date() + _td(days=1))
    return {
        'trading_day': today,
        'regular': today and (570 <= hm < 960),
        'pre':     today and (240 <= hm < 570),
        'post':    today and (960 <= hm < 1200),
        # 21:00-24:00 on the eve of a trading day, OR 00:00-04:00 on a trading day
        'night':   (hm >= 1260 and tomorrow) or (hm < 240 and today),
    }


def _ts_in_night_session(ts, et_offset):
    """True if unix timestamp `ts` falls in an overnight-session hour
    (21:00-04:00 ET). Used to tag a CARRIED price by the session it was
    actually struck in (e.g. a 3:50am night print still showing at 4:05am)."""
    from datetime import datetime as _dt, timezone as _tz
    if not ts:
        return False
    h = (_dt.fromtimestamp(ts, _tz.utc) + et_offset).hour
    return h >= 21 or h < 4


# ---------------------------------------------------------------------------
# Yahoo cookie + crumb session. Yahoo's quote endpoints (v7 quote, quoteSummary)
# now reject requests that lack a session cookie and ?crumb=, and those are the
# only endpoints that carry the "Overnight" price (overnightMarketPrice/Time) --
# the v8 chart feed does not. Unauthenticated calls fail silently, which left the
# NIGHT price frozen at the 8pm print. Cached 30 min; failed attempts are
# throttled so a blocked network can't cause a request storm.
# ---------------------------------------------------------------------------
_YF_UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
          '(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36')
_yf_session = {'opener': None, 'crumb': None, 'ts': 0.0, 'fail_ts': 0.0}
_yf_session_lock = threading.Lock()
_YF_CRUMB_TTL = 1800


def _yahoo_session(force=False):
    """Returns (opener, crumb), or (None, None) if a crumb can't be obtained."""
    import http.cookiejar
    with _yf_session_lock:
        now = _time.time()
        if not force and _yf_session['crumb'] and now - _yf_session['ts'] < _YF_CRUMB_TTL:
            return _yf_session['opener'], _yf_session['crumb']
        if now - _yf_session['fail_ts'] < 30:
            return None, None
        try:
            jar = http.cookiejar.CookieJar()
            opener = urllib.request.build_opener(
                urllib.request.HTTPCookieProcessor(jar),
                urllib.request.HTTPSHandler(context=ssl_ctx))
            hdrs = {'User-Agent': _YF_UA, 'Accept': '*/*'}
            for seed in ('https://fc.yahoo.com', 'https://finance.yahoo.com'):
                try:
                    opener.open(urllib.request.Request(seed, headers=hdrs), timeout=8).read(256)
                except urllib.error.HTTPError:
                    pass   # fc.yahoo.com answers 404 but still sets the cookie
                except Exception:
                    continue
                if len(jar):
                    break
            with opener.open(urllib.request.Request(
                    'https://query1.finance.yahoo.com/v1/test/getcrumb', headers=hdrs), timeout=8) as r:
                crumb = r.read().decode('utf-8', 'ignore').strip()
            if not crumb or '<' in crumb or ' ' in crumb or len(crumb) > 40:
                raise RuntimeError(f'unusable crumb response: {crumb[:40]!r}')
            _yf_session.update(opener=opener, crumb=crumb, ts=now)
            print(f"[yahoo-crumb] session established (crumb len {len(crumb)})")
            return opener, crumb
        except Exception as ex:
            _yf_session['fail_ts'] = now
            print(f"[yahoo-crumb] could not obtain crumb: {ex}")
            return None, None


def _yahoo_crumb_get_json(url, timeout=8):
    """GET a Yahoo JSON endpoint with cookie+crumb; refreshes the session once on 401/403."""
    last = None
    for attempt in (0, 1):
        opener, crumb = _yahoo_session(force=(attempt == 1))
        if not crumb:
            raise RuntimeError('no yahoo crumb')
        full = f"{url}{'&' if '?' in url else '?'}crumb={urllib.parse.quote(crumb)}"
        try:
            with opener.open(urllib.request.Request(
                    full, headers={'User-Agent': _YF_UA, 'Accept': 'application/json'}),
                    timeout=timeout) as r:
                return json.loads(r.read())
        except urllib.error.HTTPError as e:
            last = e
            if e.code in (401, 403) and attempt == 0:
                continue
            raise
    raise last


# ---------------------------------------------------------------------------
# Overnight price from Yahoo's quote PAGE. Yahoo's JSON APIs (v7 quote, quoteSummary,
# v8 chart) do NOT carry the 8pm-4am "Overnight" (Blue Ocean / BOATS) price -- they
# return overnightMarketPrice=null and the chart stops at 7:58pm. The quote page itself
# does: its embedded data holds overnightMarketTime followed by overnightMarketPrice
# {raw:...} next to "symbol":"<SYM>" (and the HTML has data-testid="qsp-overnight-price").
# The page is ~1 MB, so results (including failures) are cached per symbol.
# ---------------------------------------------------------------------------
_YF_PAGE_TTL = 20
_yf_page_cache = {}        # SYM -> (fetched_at, result_or_None)
_yf_page_locks = {}
_yf_page_locks_guard = threading.Lock()
_OV_TIME_PRICE = re.compile(
    r'overnightMarketTime\\*"\s*:\s*(\d{9,11})\s*,\s*\\*"overnightMarketPrice\\*"\s*:\s*\{\s*\\*"raw\\*"\s*:\s*([0-9]+(?:\.[0-9]+)?)')
_OV_PRICE_TIME = re.compile(
    r'overnightMarketPrice\\*"\s*:\s*\{\s*\\*"raw\\*"\s*:\s*([0-9]+(?:\.[0-9]+)?)[^{}]*\}\s*,\s*\\*"overnightMarketTime\\*"\s*:\s*(\d{9,11})')
_OV_HTML_PRICE = re.compile(r'data-testid="qsp-overnight-price"[^>]*>\s*([0-9][0-9,]*(?:\.[0-9]+)?)')


def _parse_yahoo_overnight_html(html, sym):
    """Pure parser. Returns {'price','time','source'} or None."""
    sym_pat = re.compile(r'\\*"symbol\\*"\s*:\s*\\*"' + re.escape(sym.upper()) + r'\\*"')
    cands = [(int(m.group(1)), float(m.group(2)), m.end()) for m in _OV_TIME_PRICE.finditer(html)]
    cands += [(int(m.group(2)), float(m.group(1)), m.end()) for m in _OV_PRICE_TIME.finditer(html)]
    # Prefer the data block that is confirmed to belong to THIS symbol
    # (the page can also embed other symbols' quotes).
    for t, p, end in sorted(cands, key=lambda c: -c[0]):
        if p > 0 and sym_pat.search(html, max(0, end - 1500), end + 1500):
            return {'price': p, 'time': t, 'source': 'page-json'}
    # Fallback: the visible overnight price element (belongs to the page's own symbol).
    m = _OV_HTML_PRICE.search(html)
    if m and 'marketIcon OVERNIGHT' in html:
        try:
            p = float(m.group(1).replace(',', ''))
        except ValueError:
            return None
        if p > 0:
            return {'price': p, 'time': int(_time.time()), 'source': 'page-html'}
    return None


def _yahoo_overnight_from_page(sym, force=False):
    """Cached fetch + parse of finance.yahoo.com/quote/<SYM>. Never raises."""
    key = sym.upper()
    with _yf_page_locks_guard:
        lock = _yf_page_locks.setdefault(key, threading.Lock())
    with lock:
        now = _time.time()
        hit = _yf_page_cache.get(key)
        if hit and not force and now - hit[0] < _YF_PAGE_TTL:
            return hit[1]
        result = None
        try:
            req = urllib.request.Request(
                'https://finance.yahoo.com/quote/' + urllib.parse.quote(key) + '/',
                headers={'User-Agent': _YF_UA, 'Accept': 'text/html,application/xhtml+xml',
                         'Accept-Language': 'en-US,en;q=0.9'})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=12) as r:
                html = r.read().decode('utf-8', 'ignore')
            result = _parse_yahoo_overnight_html(html, key)
            print(f"[overnight-page] {key}: " + (f"{result['price']} @ {result['time']} via {result['source']}" if result else "no overnight data on page"))
        except Exception as ex:
            print(f"[overnight-page] {key}: fetch failed: {ex}")
        _yf_page_cache[key] = (now, result)
        return result


# ---------------------------------------------------------------------------
# Overnight price history. Yahoo's chart feed has no candles for the 9pm-4am overnight
# session (they stop at ~8pm and resume at the 4am pre-market), so the sparkline would freeze.
# Every overnight price the proxy reads (see _yahoo_overnight_from_page) is recorded here as a
# (time, price) point -- one per minute -- persisted to a small file so a restart keeps the night,
# and merged into /yahoo chart responses by timestamp. Yahoo's own candles always win any overlap,
# so when Yahoo's 4am pre-market candles (or any real overnight candles) appear they simply extend
# or replace our points: no switch-over logic.
# ---------------------------------------------------------------------------
_ONH_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".overnight_history.json")
_ONH_RETAIN_S = 36 * 3600
_ONH_SAVE_EVERY_S = 30
_onh = {}                       # SYM -> {minute_start_ts: [print_ts, price]}
_onh_lock = threading.Lock()
_onh_state = {'dirty': False, 'last_save': 0.0}


def _onh_prune_locked(now):
    cutoff = now - _ONH_RETAIN_S
    for sym in list(_onh):
        pts = _onh[sym]
        for k in [k for k, v in pts.items() if v[0] < cutoff]:
            del pts[k]
        if not pts:
            del _onh[sym]


def _onh_load():
    try:
        if os.path.exists(_ONH_FILE):
            with open(_ONH_FILE, 'r') as f:
                raw = json.load(f)
            now = _time.time()
            with _onh_lock:
                _onh.clear()
                for sym, pts in (raw or {}).items():
                    clean = {}
                    for k, v in pts.items():
                        try:
                            clean[int(k)] = [int(v[0]), float(v[1])]
                        except Exception:
                            continue
                    if clean:
                        _onh[str(sym).upper()] = clean
                _onh_prune_locked(now)
    except Exception as ex:
        print(f"[overnight-history] could not load {_ONH_FILE}: {ex} (starting empty)")
        with _onh_lock:
            _onh.clear()


def _onh_save(force=False):
    now = _time.time()
    with _onh_lock:
        if not _onh_state['dirty']:
            return
        if not force and now - _onh_state['last_save'] < _ONH_SAVE_EVERY_S:
            return
        _onh_prune_locked(now)
        snap = {sym: {str(k): v for k, v in pts.items()} for sym, pts in _onh.items()}
        _onh_state['dirty'] = False
        _onh_state['last_save'] = now
    try:
        tmp = _ONH_FILE + '.tmp'
        with open(tmp, 'w') as f:
            json.dump(snap, f)
        os.replace(tmp, _ONH_FILE)
    except Exception as ex:
        print(f"[overnight-history] save failed: {ex}")
        with _onh_lock:
            _onh_state['dirty'] = True


def _onh_record(sym, ts, price):
    """Remember one overnight print (one slot per minute, the latest print in that minute wins)."""
    try:
        ts = int(ts); price = float(price)
    except Exception:
        return
    if not sym or ts <= 0 or price <= 0:
        return
    key = sym.upper()
    with _onh_lock:
        pts = _onh.setdefault(key, {})
        slot = ts // 60 * 60
        cur = pts.get(slot)
        if cur is None or ts >= cur[0]:
            if cur is None or cur[1] != price or cur[0] != ts:
                pts[slot] = [ts, price]
                _onh_state['dirty'] = True
    _onh_save()


def _onh_merge_into_chart(data, sym, interval, now=None):
    """Add recorded overnight points to a Yahoo v8 chart response (in place). Yahoo candles win any
    overlap. Returns how many points were added. Never raises past its caller's try/except."""
    m = re.fullmatch(r'(\d+)m', interval or '')
    key = (sym or '').upper()
    if not m or not key or key.endswith('=F') or key.startswith('^'):
        return 0
    step = int(m.group(1)) * 60
    with _onh_lock:
        pts = [tuple(v) for v in _onh.get(key, {}).values()]
    if not pts:
        return 0
    res = data['chart']['result'][0]
    ts_list = res.get('timestamp') or []
    ind = res.get('indicators') or {}
    q = (ind.get('quote') or [None])[0]
    if not ts_list or not q or not isinstance(q.get('close'), list) or len(q['close']) != len(ts_list):
        return 0
    series = {k: v for k, v in q.items() if isinstance(v, list)}
    if any(len(v) != len(ts_list) for v in series.values()):
        return 0
    occupied = {t // step * step for t, c in zip(ts_list, q['close']) if t is not None and c is not None}
    first_ts = min(t for t in ts_list if t is not None)
    now = now or _time.time()
    new = {}
    for t, p in sorted(pts):                     # oldest first, so the latest print per bucket wins
        k = t // step * step
        if k in occupied or k < first_ts or k > now + 120:
            continue
        new[k] = p
    if not new:
        return 0
    rows = []
    for i, t in enumerate(ts_list):
        rows.append((t if t is not None else 0, {k: v[i] for k, v in series.items()}))
    for k, p in new.items():
        rows.append((k, {n: (0 if n == 'volume' else p) for n in series}))
    rows.sort(key=lambda r: r[0])
    res['timestamp'] = [r[0] for r in rows]
    for n in series:
        q[n] = [r[1].get(n) for r in rows]
    ind.pop('adjclose', None)                    # intraday charts don't use it; lengths would no longer match
    return len(new)


_onh_load()
import atexit as _atexit
_atexit.register(lambda: _onh_save(force=True))


# ---------------------------------------------------------------------------
# Mempool mini view (header widget) — /mempool-mini
# One combined, short-cached call so the header widget makes a single request
# per poll and mempool.space sees at most one upstream pair every ~10s no
# matter how many tabs/polls hit this proxy. On an upstream failure the last
# good copy is served (flagged stale) instead of blanking the widget.
# ---------------------------------------------------------------------------
_MEMPOOL_MINI_TTL = 10
_mempool_mini_cache = {"ts": 0.0, "data": None}
_mempool_mini_lock = threading.Lock()
_mempool_mini_fetch_lock = threading.Lock()

def _parse_mempool_mini(blocks_json, mempool_blocks_json):
    """Pure parser (kept separate so it can be tested without a network).
    blocks_json: /api/v1/blocks (newest first). mempool_blocks_json:
    /api/v1/fees/mempool-blocks (projected next blocks, soonest first) or
    None. Returns {"blocks": [...up to 3 newest mined...], "next": {...}|None}.
    Raises ValueError if there is no usable mined block at all."""
    out_blocks = []
    for b in (blocks_json or []):
        if not isinstance(b, dict) or b.get("height") is None:
            continue
        ex = b.get("extras") or {}
        pool = (ex.get("pool") or {}).get("name") or "Unknown"
        fr = ex.get("feeRange") or []
        out_blocks.append({
            "height": b.get("height"),
            "id": b.get("id"),
            "ts": b.get("timestamp"),
            "txs": b.get("tx_count"),
            "fee": ex.get("medianFee"),
            "fee_lo": fr[0] if len(fr) > 0 else None,
            "fee_hi": fr[-1] if len(fr) > 0 else None,
            "pool": pool,
        })
        if len(out_blocks) >= 3:
            break
    if not out_blocks:
        raise ValueError("no usable blocks in mempool.space response")
    nxt = None
    if isinstance(mempool_blocks_json, list) and mempool_blocks_json \
            and isinstance(mempool_blocks_json[0], dict):
        m = mempool_blocks_json[0]
        fr = m.get("feeRange") or []
        nxt = {
            "txs": m.get("nTx"),
            "fee": m.get("medianFee"),
            "fee_lo": fr[0] if len(fr) > 0 else None,
            "fee_hi": fr[-1] if len(fr) > 0 else None,
            "vsize": m.get("blockVSize"),
        }
    return {"blocks": out_blocks, "next": nxt}

_MEMPOOL_MINI_BASES = [_MEMPOOL_BASE] + [b for b in ("https://mempool.space", "https://mempool.emzy.de") if b != _MEMPOOL_BASE]

def _mempool_mini_get_json(path):
    """v2.12.2: tries each mempool host in turn (same API) so one host being blocked/rate-limited
    (HTTP 429/403) no longer blanks the header widget."""
    last = None
    for base in _MEMPOOL_MINI_BASES:
        try:
            req = urllib.request.Request(base + path, headers={
                "User-Agent": "Mozilla/5.0",
                "Accept": "application/json",
                "Referer": base + "/",
            })
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=6) as r:
                return json.loads(r.read().decode("utf-8", errors="replace"))
        except Exception as e:
            last = e
            print(f"[mempool-mini] {base}{path} failed: {e}")
    raise last

def _mempool_mini_data():
    """Returns (data, stale). Fresh cache -> served as-is; otherwise one
    upstream attempt (serialized so concurrent callers don't stampede);
    on failure the last good copy is returned with stale=True, or None."""
    global _mempool_mini_last_req
    now = _time.time()
    _mempool_mini_last_req = now
    with _mempool_mini_lock:
        c = dict(_mempool_mini_cache)
    if c["data"] is not None and now - c["ts"] < _MEMPOOL_MINI_TTL:
        return c["data"], False
    # v2.12.3: stale-while-revalidate. A page refresh gets the last good copy instantly (up to 3 min old)
    # while a background thread refreshes it, instead of waiting on mempool.space.
    if c["data"] is not None and now - c["ts"] < 180 and not _mempool_mini_fetch_lock.locked():
        threading.Thread(target=_mempool_mini_bg, daemon=True).start()
        return c["data"], False
    with _mempool_mini_fetch_lock:
        now = _time.time()
        with _mempool_mini_lock:
            c = dict(_mempool_mini_cache)
        if c["data"] is not None and now - c["ts"] < _MEMPOOL_MINI_TTL:
            return c["data"], False
        try:
            blocks = _mempool_mini_get_json("/api/v1/blocks")
            try:
                mb = _mempool_mini_get_json("/api/v1/fees/mempool-blocks")
            except Exception as e:
                print(f"[mempool-mini] mempool-blocks failed (blocks ok): {e}")
                mb = None
            data = _parse_mempool_mini(blocks, mb)
            with _mempool_mini_lock:
                _mempool_mini_cache["ts"] = _time.time()
                _mempool_mini_cache["data"] = data
            return data, False
        except Exception as e:
            print(f"[mempool-mini] fetch failed: {e}")
            return c["data"], True

_mempool_mini_last_req = 0.0
def _mempool_mini_bg():
    try:
        with _mempool_mini_lock:
            c = dict(_mempool_mini_cache)
        if _time.time() - c["ts"] < _MEMPOOL_MINI_TTL:
            return
        with _mempool_mini_fetch_lock:
            blocks = _mempool_mini_get_json("/api/v1/blocks")
            try:
                mb = _mempool_mini_get_json("/api/v1/fees/mempool-blocks")
            except Exception:
                mb = None
            data = _parse_mempool_mini(blocks, mb)
            with _mempool_mini_lock:
                _mempool_mini_cache["ts"] = _time.time()
                _mempool_mini_cache["data"] = data
    except Exception as e:
        print(f"[mempool-mini] background refresh failed: {e}")

def _mempool_mini_warm_loop():
    """Warms the cache at proxy start, then keeps it fresh while the dashboard is being used
    (a request within the last 5 minutes), so a page load never waits on a cold upstream call."""
    first = True
    while True:
        try:
            if first or _time.time() - _mempool_mini_last_req < 300:
                _mempool_mini_bg()
        except Exception:
            pass
        first = False
        _time.sleep(8)

# ═══════════════════════════════════════════════════════════
#  ESPN SPORTS — favorite teams, header game chips, team / league /
#  game windows. No API key: ESPN's public site API (the same JSON the
#  espn.com pages consume). NHL, NFL, MLB, NBA, NCAAF, NCAAB, NCAA Baseball.
#  Every endpoint tries a list of candidate URLs (ESPN serves some data from
#  more than one host/path) and keeps a stale-cache fallback: on a live
#  failure the last good copy is served (header X-Sports-Stale: 1) instead
#  of an error.
# ═══════════════════════════════════════════════════════════
_SPORTS_PATHS = {
    'nhl': 'hockey/nhl',
    'nfl': 'football/nfl',
    'mlb': 'baseball/mlb',
    'nba': 'basketball/nba',
    'ncaaf': 'football/college-football',
    'ncaab': 'basketball/mens-college-basketball',
    'ncaabaseball': 'baseball/college-baseball',
}
# ESPN "groups" id that widens a college scoreboard / team list to all of D-I (FBS / D-I hoops)
_SPORTS_GROUPS = {'ncaaf': '80', 'ncaab': '50'}
_SPORTS_SITE = 'https://site.api.espn.com/apis/site/v2/sports'
_SPORTS_V2 = 'https://site.api.espn.com/apis/v2/sports'
_SPORTS_WEB = 'https://site.web.api.espn.com/apis'
_SPORTS_UAS = [
    "MonitorTheSituation/1.0 (personal dashboard)",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
]
_SPORTS_TTL = {
    'scoreboard': 15, 'summary': 20, 'news': 300, 'standings': 600, 'rankings': 900,
    'schedule': 60, 'teams': 86400, 'team': 300, 'roster': 3600, 'teamstats': 900,
}
_sports_cache = {}
_sports_cache_lock = threading.Lock()
_SPORTS_ID_RE = re.compile(r'^[0-9A-Za-z_-]{1,24}$')
_SPORTS_DATES_RE = re.compile(r'^[0-9]{8}(-[0-9]{8})?$')


def _sports_cache_get(key, ttl):
    with _sports_cache_lock:
        entry = _sports_cache.get(key)
        if entry and (_time.time() - entry[0]) < ttl:
            return entry[1]
    return None


def _sports_cache_get_stale(key):
    with _sports_cache_lock:
        entry = _sports_cache.get(key)
        return entry[1] if entry else None


def _sports_cache_set(key, body):
    with _sports_cache_lock:
        _sports_cache[key] = (_time.time(), body)
        if len(_sports_cache) > 400:
            for k, _v in sorted(_sports_cache.items(), key=lambda kv: kv[1][0])[:200]:
                del _sports_cache[k]


def _sports_fetch(kind, urls, ttl, validate=None):
    """Fetch one ESPN JSON resource. `urls` is tried in order (first valid wins).
    Returns (body_bytes, stale). Raises only if every URL fails AND nothing is cached."""
    if isinstance(urls, str):
        urls = [urls]
    key = kind + ':' + urls[0]
    cached = _sports_cache_get(key, ttl)
    if cached is not None:
        return cached, False
    urls = _sports_expand_urls(urls)
    last_err = None
    for url in urls:
        for ua in _SPORTS_UAS:
            try:
                req = urllib.request.Request(url, headers={
                    "User-Agent": ua,
                    "Accept": "application/json,*/*",
                    "Accept-Language": "en-US,en;q=0.9",
                })
                data, _ct = _fetch_with_deadline(req, ssl_ctx, 10, 14)
                if not data or len(data) < 2:
                    raise ValueError("empty ESPN response")
                obj = json.loads(data.decode('utf-8', 'replace'))
                if validate and not validate(obj):
                    raise ValueError("unexpected ESPN payload shape")
                _sports_cache_set(key, data)
                _sports_host_ok(url)
                return data, False
            except urllib.error.HTTPError as e:
                last_err = e
                _sports_host_bad(url, e)
                if e.code in (403, 429):
                    continue      # try the next UA
                break             # 404 etc: next URL
            except Exception as e:
                last_err = e
                _sports_host_bad(url, e)
                break
    print(f"[sports] {kind} fetch failed ({last_err}) — trying stale cache", flush=True)
    stale = _sports_cache_get_stale(key)
    if stale is not None:
        return stale, True
    raise last_err or RuntimeError("sports fetch failed")


def _sports_on_team(a, tid, abbr, name):
    """True if a by-athlete row belongs to the requested team. ESPN's `team=` query param is ignored
    by this endpoint, so rows are matched on whatever team identity the athlete object carries."""
    at = (a or {}).get('athlete') or {}
    t = at.get('teamId')
    if t is None and isinstance(at.get('team'), dict):
        t = at['team'].get('id')
    if t is not None:
        return str(t) == str(tid)
    sn = str(at.get('teamShortName') or '').strip().lower()
    if abbr and sn:
        return sn == abbr.strip().lower()
    nm = str(at.get('teamName') or '').strip().lower()
    if name and nm:
        n = name.strip().lower()
        return nm == n or nm in n or n in nm
    return False


def _sports_team_players(path, tid, abbr, name, cat, keep_all=False):
    """All pages of ESPN's by-athlete stats, filtered down to ONE team. Page 1 tells us how many pages exist,
    the rest are fetched IN PARALLEL (NFL needs ~10 pages; one after another it outran the browser's timeout).
    Returns (json_bytes, stale)."""
    from concurrent.futures import ThreadPoolExecutor
    base = f"{_SPORTS_WEB}/common/v3/sports/{path}/statistics/byathlete"
    def one(page):
        q = f"region=us&lang=en&contentorigin=espn&isqualified=false&page={page}&limit=300" + (f"&category={cat}" if cat else "")
        body, stale = _sports_fetch('playerstats', [f"{base}?{q}"], _SPORTS_TTL['teamstats'],
                                    lambda o: isinstance(o, dict) and isinstance(o.get('athletes'), list))
        return json.loads(body.decode('utf-8', 'replace')), stale
    first, stale_any = one(1)
    try:
        pages = int((first.get('pagination') or {}).get('pages') or 0)
    except (TypeError, ValueError):
        pages = 0
    if not pages and len(first.get('athletes') or []) >= 300:
        pages = 12
    pages = min(pages, 20)
    mine = [a for a in (first.get('athletes') or []) if keep_all or _sports_on_team(a, tid, abbr, name)]
    if pages > 1:
        def safe(pg):
            try:
                return one(pg)
            except Exception as e:
                print(f"[sports] playerstats page {pg} failed: {e}", flush=True)
                return None
        with ThreadPoolExecutor(max_workers=8) as ex:
            for res in ex.map(safe, range(2, pages + 1)):
                if res:
                    stale_any = stale_any or res[1]
                    mine.extend(a for a in (res[0].get('athletes') or []) if keep_all or _sports_on_team(a, tid, abbr, name))
    first['athletes'] = mine
    return json.dumps(first).encode('utf-8'), stale_any


# ESPN serves the same JSON from more than one host. Some networks block or stall one of them, so
# every URL on site.api.espn.com is also tried on site.web.api.espn.com. A host that failed recently
# is tried last so a blocked host doesn't add a long wait to every request.
_SPORTS_HOST_ALTS = [('https://site.api.espn.com/apis/', 'https://site.web.api.espn.com/apis/')]
_sports_bad_hosts = {}


def _sports_host_of(url):
    m = re.match(r'^(https?://[^/]+)/', url)
    return m.group(1) if m else url


def _sports_host_bad(url, err):
    _sports_bad_hosts[_sports_host_of(url)] = _time.time()
    print(f"[sports] {_sports_host_of(url)} failed: {err}", flush=True)


def _sports_host_ok(url):
    _sports_bad_hosts.pop(_sports_host_of(url), None)


def _sports_expand_urls(urls):
    out = list(urls)
    for u in urls:
        for a, b in _SPORTS_HOST_ALTS:
            if u.startswith(a):
                alt = b + u[len(a):]
                if alt not in out:
                    out.append(alt)
    now = _time.time()
    # stable sort: URLs on a host that failed in the last 10 minutes go last
    return sorted(out, key=lambda u: 1 if (now - _sports_bad_hosts.get(_sports_host_of(u), 0)) < 600 else 0)


def _sports_find_key(obj, name, depth=0):
    """True if `name` appears as a dict key anywhere in obj (bounded depth)."""
    if depth > 6:
        return False
    if isinstance(obj, dict):
        if name in obj:
            return True
        return any(_sports_find_key(v, name, depth + 1) for v in obj.values())
    if isinstance(obj, list):
        return any(_sports_find_key(v, name, depth + 1) for v in obj[:5])
    return False



# ── ESPN stats PAGE scraper (v2.11.5) ──────────────────────────────────────────────────────────
# espn.com's team stats pages (…/team/stats/_/name/nyr and …/type/goalie/name/nyr) are server-rendered
# HTML tables. ESPN draws each table as TWO <table>s side by side (a one-column names table + the stats
# table), so we read every <table>, pair a one-column table with the multi-column one after it, and hand
# the frontend plain {title, heads, rows}. The by-athlete JSON feed is the fallback if this fails.
class _EspnTblParser(_HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.tables, self._t, self._row, self._cell = [], None, None, None
        self._title, self._in_title, self._title_depth, self._div_stack = '', False, 0, []
        self._in_thead = False
    def handle_starttag(self, tag, attrs):
        a = dict(attrs); cls = (a.get('class') or '')
        if tag == 'div':
            is_title = 'Table__Title' in cls
            self._div_stack.append(is_title)
            if is_title:
                self._in_title, self._title = True, ''
        elif tag == 'table':
            self._t = {'title': self._title.strip(), 'head': [], 'rows': []}
        elif tag == 'thead':
            self._in_thead = True
        elif tag == 'tr' and self._t is not None:
            self._row = []
        elif tag in ('td', 'th') and self._row is not None:
            self._cell = []
    def handle_endtag(self, tag):
        if tag == 'div':
            if self._div_stack and self._div_stack.pop():
                self._in_title = False
        elif tag in ('td', 'th') and self._cell is not None and self._row is not None:
            self._row.append(re.sub(r'\s+', ' ', ' '.join(self._cell)).strip())
            self._cell = None
        elif tag == 'tr' and self._row is not None and self._t is not None:
            if self._row:
                (self._t['head'] if self._in_thead else self._t['rows']).append(self._row)
            self._row = None
        elif tag == 'thead':
            self._in_thead = False
        elif tag == 'table' and self._t is not None:
            self.tables.append(self._t); self._t = None
    def handle_data(self, data):
        if self._cell is not None:
            self._cell.append(data)
        elif self._in_title:
            self._title += data


def _espn_pair_tables(tables):
    """[{'title','head','rows'}…] → [{'title','heads','rows'}…] with the names table merged into its stats table."""
    out, i = [], 0
    while i < len(tables):
        t = tables[i]
        nrows = len(t['rows'])
        one_col = nrows > 0 and all(len(r) == 1 for r in t['rows'])
        nxt = tables[i + 1] if i + 1 < len(tables) else None
        if one_col and nxt and len(nxt['rows']) == nrows and nrows and len(nxt['rows'][0]) > 1:
            h1 = (t['head'][-1] if t['head'] else ['NAME'])[:1]
            h2 = nxt['head'][-1] if nxt['head'] else []
            rows = [a + b for a, b in zip(t['rows'], nxt['rows'])]
            out.append({'title': t['title'] or nxt['title'], 'heads': h1 + h2, 'rows': rows})
            i += 2
            continue
        if nrows and len(t['rows'][0]) > 1:
            out.append({'title': t['title'], 'heads': (t['head'][-1] if t['head'] else []), 'rows': t['rows']})
        i += 1
    # keep only well-formed tables (every row as wide as the header)
    good = []
    for t in out:
        w = len(t['heads'])
        if w >= 3:
            t['rows'] = [r for r in t['rows'] if len(r) == w]
            if t['rows']:
                good.append(t)
    return good


_SPORTS_PAGE_SPORT = {'nhl': 'nhl', 'nfl': 'nfl', 'mlb': 'mlb', 'nba': 'nba',
                      'ncaaf': 'college-football', 'ncaab': 'mens-college-basketball', 'ncaabaseball': 'college-baseball'}
_ESPN_PAGE_UA = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Safari/605.1.15"


def _sports_statspage(lg, tid, abbr, view):
    """Scrape espn.com's team stats page → (json_bytes, stale). Raises if nothing usable and nothing cached."""
    seg = _SPORTS_PAGE_SPORT[lg]
    who = (f"/id/{tid}" if lg.startswith('ncaa') else f"/name/{abbr.lower()}")
    typ = '/type/goalie' if (view == 'goalie' and lg == 'nhl') else ''
    url = f"https://www.espn.com/{seg}/team/stats/_/{typ.strip('/') + '/' if typ else ''}{who.strip('/')}"
    key = 'statspage:' + url
    cached = _sports_cache_get(key, _SPORTS_TTL['teamstats'])
    if cached is not None:
        return cached, False
    try:
        req = urllib.request.Request(url, headers={"User-Agent": _ESPN_PAGE_UA, "Accept": "text/html,*/*",
                                                   "Accept-Language": "en-US,en;q=0.9"})
        data, _ct = _fetch_with_deadline(req, ssl_ctx, 10, 15)
        if not data or len(data) < 3000:
            raise ValueError("ESPN stats page came back empty")
        p = _EspnTblParser()
        p.feed(data.decode('utf-8', 'replace'))
        tables = _espn_pair_tables(p.tables)
        if not tables:
            raise ValueError("no stats tables found on the ESPN page")
        body = json.dumps({'tables': tables, 'source': url}).encode('utf-8')
        _sports_cache_set(key, body)
        return body, False
    except Exception as e:
        print(f"[sports] statspage failed ({e}) — trying stale cache", flush=True)
        stale = _sports_cache_get_stale(key)
        if stale is not None:
            return stale, True
        raise


def _sports_core_odds(path, eid):
    """ESPN's core odds feed — has the line (moneyline / puck line / total) for games whose summary + scoreboard
    carry none (typical for NHL days ahead). Returns a list of odds dicts (possibly empty)."""
    lgname = path.split('/')[-1]
    base = f"https://sports.core.api.espn.com/v2/sports/{path.split('/')[0]}/leagues/{lgname}/events/{eid}/competitions/{eid}/odds?lang=en&region=us"
    try:
        body, _stale = _sports_fetch('odds', base, 300, lambda o: isinstance(o, dict) and isinstance(o.get('items'), list))
        items = json.loads(body.decode('utf-8', 'replace')).get('items') or []
        out = []
        for it in items[:4]:
            if isinstance(it, dict) and set(it.keys()) <= {'$ref'} and it.get('$ref'):
                ref = it['$ref'].replace('http://', 'https://')
                try:
                    b2, _s = _sports_fetch('odds', ref, 300, lambda o: isinstance(o, dict))
                    it = json.loads(b2.decode('utf-8', 'replace'))
                except Exception as e2:
                    print(f"[sports] core odds ref failed: {e2}", flush=True)
                    continue
            out.append(it)
        print(f"[sports] ESPN core odds for {eid}: {len(items)} item(s), {sum(1 for o in out if _odds_usable(o))} usable", flush=True)
        return out
    except Exception as e:
        print(f"[sports] core odds unavailable for {eid}: {e}", flush=True)
        return []


def _odds_usable(o):
    """True when an ESPN odds entry carries an actual number (some future-game entries are provider-only shells)."""
    if not isinstance(o, dict):
        return False
    if o.get('details') or o.get('overUnder') not in (None, '') or o.get('spread') not in (None, '', 0):
        return True
    for k in ('awayTeamOdds', 'homeTeamOdds'):
        if isinstance(o.get(k), dict) and o[k].get('moneyLine') is not None:
            return True
    ml = o.get('moneyline')
    return isinstance(ml, dict) and bool(ml.get('home') or ml.get('away'))


def _sports_summary_with_odds(body, path, eid):
    """If the game summary has no usable odds, graft the core-API odds onto it as `pickcenter`."""
    try:
        obj = json.loads(body.decode('utf-8', 'replace'))
        have = obj.get('pickcenter') or obj.get('odds')
        if not have:
            comp = ((obj.get('header') or {}).get('competitions') or [{}])[0]
            have = comp.get('odds')
        if have and any(_odds_usable(o) for o in (have if isinstance(have, list) else [have])):
            return body
        items = _sports_core_odds(path, eid)
        if not items:
            return body
        obj['pickcenter'] = items
        return json.dumps(obj).encode('utf-8')
    except Exception as e:
        print(f"[sports] odds graft failed: {e}", flush=True)
        return body


def _sports_statsdiag(lg, tid, abbr):
    """/sports-statsdiag?league=nhl&id=13&abbr=nyr — probes ESPN from THIS machine: the stats page (status, size,
    tables found) and which by-athlete `category` values ESPN accepts. Read-only, nothing cached."""
    path = _SPORTS_PATHS[lg]
    out = {'page': {}, 'byathlete': {}}
    def probe(url, ua, html=False):
        t0 = _time.time()
        try:
            req = urllib.request.Request(url, headers={"User-Agent": ua, "Accept": ("text/html,application/xhtml+xml,*/*;q=0.8" if html else "application/json,*/*"),
                                                       "Accept-Language": "en-US,en;q=0.9", "Upgrade-Insecure-Requests": "1" if html else "0"})
            with urllib.request.urlopen(req, timeout=10, context=ssl_ctx) as r:
                data = r.read(2_000_000)
                return {'status': r.status, 'bytes': len(data), 'seconds': round(_time.time() - t0, 2),
                        'encoding': r.headers.get('Content-Encoding'), 'head': data[:200].decode('utf-8', 'replace')}, data
        except urllib.error.HTTPError as e:
            body = b''
            try: body = e.read(300)
            except Exception: pass
            return {'status': e.code, 'seconds': round(_time.time() - t0, 2), 'body': body.decode('utf-8', 'replace')}, b''
        except Exception as e:
            return {'error': str(e), 'seconds': round(_time.time() - t0, 2)}, b''
    seg = _SPORTS_PAGE_SPORT[lg]
    page = f"https://www.espn.com/{seg}/team/stats/_/" + (f"id/{tid}" if lg.startswith('ncaa') else f"name/{abbr.lower()}")
    for label, ua in (('safari', _ESPN_PAGE_UA), ('chrome', _SPORTS_UAS[1])):
        info, data = probe(page, ua, html=True)
        if data:
            p = _EspnTblParser(); p.feed(data.decode('utf-8', 'replace'))
            info['tables'] = [{'title': t['title'], 'heads': t['heads'][:6], 'rows': len(t['rows'])} for t in _espn_pair_tables(p.tables)]
        out['page'][label] = info
    base = f"{_SPORTS_WEB}/common/v3/sports/{path}/statistics/byathlete?region=us&lang=en&contentorigin=espn&isqualified=false&page=1&limit=3"
    for cat in ('', 'general', 'skating', 'skaters', 'goaltending', 'goalies', 'goalie', 'offensive', 'scoring', 'defensive', 'penalties'):
        info, data = probe(base + ('&category=' + cat if cat else ''), _SPORTS_UAS[1])
        if data:
            try:
                o = json.loads(data.decode('utf-8', 'replace'))
                info['categories'] = [{'name': c.get('name'), 'names': (c.get('names') or [])[:30]} for c in (o.get('categories') or [])]
                info['sample_athlete_cats'] = [c.get('name') for c in ((o.get('athletes') or [{}])[0].get('categories') or [])]
                info.pop('head', None)
            except Exception:
                pass
        out['byathlete'][cat or '(none)'] = info
    return json.dumps(out, indent=2).encode('utf-8')


# ── second odds source (v2.11.6): ESPN has no NHL line days ahead; Action Network's public scoreboard does ──
_ODDS_UA = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36"
_AN_LEAGUE = {'nhl': 'nhl', 'nfl': 'nfl', 'mlb': 'mlb', 'nba': 'nba', 'ncaaf': 'ncaaf', 'ncaab': 'ncaab'}


def _odds_num(v):
    try:
        return float(str(v).replace('o', '').replace('u', '').replace('+', ''))
    except (TypeError, ValueError):
        return None


def _odds_pick_book(markets):
    """markets = {bookId: {'event': {'moneyline': [...], 'spread': [...], 'total': [...]}}} → the first book with a moneyline."""
    if not isinstance(markets, dict):
        return None, None
    order = [k for k in ('15', '30', '75', '79', '68') if k in markets] + [k for k in markets if k not in ('15', '30', '75', '79', '68')]
    for k in order:
        ev = (markets.get(k) or {}).get('event') or {}
        if ev.get('moneyline') or ev.get('total'):
            return k, ev
    return None, None


def _odds_parse_actionnetwork(obj, away_ab, home_ab, away_nm, home_nm):
    def norm(x):
        return re.sub(r'[^a-z]', '', (x or '').lower())
    want = {norm(away_ab), norm(home_ab)} - {''}
    wn = {norm((away_nm or '').split()[-1] if away_nm else ''), norm((home_nm or '').split()[-1] if home_nm else '')} - {''}
    for g in (obj.get('games') or []):
        teams = g.get('teams') or []
        keys = set()
        for t in teams:
            keys |= {norm(t.get('abbr')), norm(t.get('short_name')), norm((t.get('full_name') or '').split()[-1] if t.get('full_name') else ''),
                     norm(t.get('display_name'))}
        if not ((want and want <= keys) or (wn and wn <= keys)):
            continue
        aid, hid = g.get('away_team_id'), g.get('home_team_id')
        book, ev = _odds_pick_book(g.get('markets'))
        if not ev:
            continue
        out = {'provider': 'Consensus', 'awayML': None, 'homeML': None, 'total': None, 'spread': None, 'spreadTeam': None}
        for m in ev.get('moneyline') or []:
            side = m.get('side')
            tid = m.get('team_id')
            if side == 'away' or (tid is not None and tid == aid):
                out['awayML'] = _odds_num(m.get('odds'))
            elif side == 'home' or (tid is not None and tid == hid):
                out['homeML'] = _odds_num(m.get('odds'))
        for m in ev.get('total') or []:
            if m.get('side') == 'over' and m.get('value') is not None:
                out['total'] = m.get('value')
        for m in ev.get('spread') or []:
            v = _odds_num(m.get('value'))
            if v is not None and (out['spread'] is None or v < 0):
                out['spread'] = v
                out['spreadTeam'] = m.get('side') or ('away' if m.get('team_id') == aid else 'home')
        for k in ('awayML', 'homeML'):
            if out[k] is not None:
                out[k] = int(out[k])
        if out['awayML'] is None and out['homeML'] is None and out['total'] is None:
            continue
        return out
    return None


def _odds_get_json(url, label, headers=None, diag=None):
    """GET + JSON-decode one odds URL with caching (5 min) and a stale fallback. Logs the HTTP status on failure."""
    key = 'odds:' + url
    cached = _sports_cache_get(key, 300)
    if cached is not None:
        try:
            return json.loads(cached.decode('utf-8'))
        except Exception:
            pass
    hdr = {"User-Agent": _ODDS_UA, "Accept": "application/json, text/plain, */*", "Accept-Language": "en-US,en;q=0.9"}
    hdr.update(headers or {})
    try:
        req = urllib.request.Request(url, headers=hdr)
        raw, _ct = _fetch_with_deadline(req, ssl_ctx, 10, 14)
        obj = json.loads(raw.decode('utf-8', 'replace'))
        _sports_cache_set(key, raw)
        if diag is not None:
            diag.update({'url': url, 'status': 200, 'bytes': len(raw)})
        return obj
    except urllib.error.HTTPError as e:
        print(f"[sports] {label} odds: HTTP {e.code} for {url.split('?')[0]}", flush=True)
        if diag is not None:
            diag.update({'url': url, 'status': e.code})
    except Exception as e:
        print(f"[sports] {label} odds failed: {e}", flush=True)
        if diag is not None:
            diag.update({'url': url, 'error': str(e)})
    stale = _sports_cache_get_stale(key)
    try:
        return json.loads(stale.decode('utf-8')) if stale else None
    except Exception:
        return None


_AN_BOOKS = "15,30,76,75,123,69,68,972,71,247,79"


def _odds_actionnetwork(lg, away_ab, home_ab, away_nm, home_nm, dates, diag=None):
    an = _AN_LEAGUE.get(lg)
    if not an:
        return None
    d = f"&date={dates}" if dates else ""
    # the website's own API moved from /web/v1 to /web/v2 (the old URL now answers 404); try both, v2 first
    urls = [f"https://api.actionnetwork.com/web/v2/scoreboard/{an}?bookIds={_AN_BOOKS}&periods=event{d}",
            f"https://api.actionnetwork.com/web/v2/scoreboard/publicbetting/{an}?bookIds={_AN_BOOKS}{d}",
            f"https://api.actionnetwork.com/web/v1/scoreboard/{an}?bookIds={_AN_BOOKS}&period=game{d}"]
    hdrs = {"Origin": "https://www.actionnetwork.com", "Referer": "https://www.actionnetwork.com/"}
    for u in urls:
        dg = {}
        obj = _odds_get_json(u, 'actionnetwork', hdrs, dg)
        if isinstance(obj, dict):
            gs = obj.get('games') or []
            if diag is not None:
                diag.update(dg); diag['events'] = len(gs)
                diag['sample'] = [' @ '.join((t.get('full_name') or t.get('display_name') or '?') for t in (g.get('teams') or [])[:2]) for g in gs[:3]]
            res = _odds_parse_actionnetwork(obj, away_ab, home_ab, away_nm, home_nm)
            if res:
                return res
            if gs:
                break          # endpoint works but the game has no line there — other variants return the same games
        elif diag is not None:
            diag.update(dg)
    return None


_FD_PAGE = {'nhl': ['nhl'], 'nfl': ['nfl'], 'nba': ['nba'], 'mlb': ['mlb'], 'ncaaf': ['ncaaf', 'college-football'], 'ncaab': ['ncaab', 'college-basketball']}
_FD_HOSTS = ['sbapi.nj.sportsbook.fanduel.com', 'sbapi.ny.sportsbook.fanduel.com']


def _odds_parse_fanduel(obj, away_nm, home_nm):
    """FanDuel content-managed-page JSON: attachments.events{id:{name:'Away @ Home'}}, attachments.markets{id:{eventId,marketName,runners[]}}."""
    def norm(x):
        return re.sub(r'[^a-z]', '', (x or '').lower())
    def last(n):
        return norm((n or '').split()[-1]) if n else ''
    la, lh = last(away_nm), last(home_nm)
    att = (obj or {}).get('attachments') if isinstance(obj, dict) else None
    if not la or not lh or not isinstance(att, dict):
        return None
    events, markets = att.get('events') or {}, att.get('markets') or {}
    SPREAD = ('puck line', 'run line', 'spread', 'point spread')
    TOTAL = ('total', 'total goals', 'total points', 'total runs', 'game total')
    def american(r):
        v = (((r.get('winRunnerOdds') or {}).get('americanDisplayOdds') or {}).get('americanOdds'))
        v = _odds_num(str(v).replace('\u2212', '-').replace('EVEN', '+100')) if v not in (None, '') else None
        return int(v) if v is not None and abs(v) >= 100 else None
    for eid, ev in events.items():
        name = ev.get('name') or ''
        if '@' not in name:
            continue
        a, h = [x.strip() for x in name.split('@', 1)]
        if not (norm(a).endswith(la) and norm(h).endswith(lh)):
            continue
        out = {'provider': 'FanDuel', 'awayML': None, 'homeML': None, 'total': None, 'spread': None, 'spreadTeam': None}
        for m in markets.values():
            if str(m.get('eventId')) != str(ev.get('eventId', eid)):
                continue
            mn = (m.get('marketName') or '').strip().lower()
            runners = [r for r in (m.get('runners') or []) if (r.get('runnerStatus') or 'ACTIVE') == 'ACTIVE']
            if mn == 'moneyline':
                for r in runners:
                    rn, v = norm(r.get('runnerName')), american(r)
                    if v is None:
                        continue
                    if rn.endswith(la):
                        out['awayML'] = v
                    elif rn.endswith(lh):
                        out['homeML'] = v
            elif mn in SPREAD:
                for r in runners:
                    hc, rn = _odds_num(r.get('handicap')), norm(r.get('runnerName'))
                    if hc is not None and hc < 0 and out['spread'] is None:
                        out['spread'] = hc
                        out['spreadTeam'] = 'away' if rn.endswith(la) else ('home' if rn.endswith(lh) else None)
            elif mn in TOTAL:
                for r in runners:
                    if 'over' in (r.get('runnerName') or '').lower() and out['total'] is None:
                        out['total'] = _odds_num(r.get('handicap'))
        if out['awayML'] is None and out['homeML'] is None and out['total'] is None:
            continue
        return out
    return None


def _odds_fanduel(lg, away_nm, home_nm, diag=None):
    for page in _FD_PAGE.get(lg, []):
        for host in _FD_HOSTS:
            u = (f"https://{host}/api/content-managed-page?page=CUSTOM&customPageId={page}&pbHorizontal=false"
                 f"&_ak=Fh2wWy7jwFRPyZdV&timezone=America%2FNew_York")
            dg = {}
            obj = _odds_get_json(u, 'fanduel', {"Origin": "https://sportsbook.fanduel.com", "Referer": "https://sportsbook.fanduel.com/"}, dg)
            if isinstance(obj, dict):
                evs = ((obj.get('attachments') or {}).get('events') or {})
                if diag is not None:
                    diag.update(dg); diag['events'] = len(evs); diag['sample'] = [(e.get('name') or '?') for e in list(evs.values())[:3]]
                try:
                    res = _odds_parse_fanduel(obj, away_nm, home_nm)
                except Exception as e:
                    print(f"[sports] fanduel parse failed: {e}", flush=True)
                    res = None
                if res:
                    return res
                if evs:
                    return None      # feed answered with games but not this one — no line posted yet
            elif diag is not None:
                diag.update(dg)
    return None


def _sports_odds(lg, away_ab, home_ab, away_nm, home_nm, dates, diag=None):
    """Ask every source at once (so one slow site can't stack up 14 s waits) and use the first hit in priority order."""
    if lg not in _AN_LEAGUE:
        return {'none': True}
    srcs = [('actionnetwork', lambda dg: _odds_actionnetwork(lg, away_ab, home_ab, away_nm, home_nm, dates, dg)),
            ('fanduel', lambda dg: _odds_fanduel(lg, away_nm, home_nm, dg)),
            ('draftkings', lambda dg: _odds_draftkings(lg, away_nm, home_nm)),
            ('bovada', lambda dg: _odds_bovada(lg, away_ab, home_ab, away_nm, home_nm, dg))]
    box, diags = {}, {n: {} for n, _ in srcs}
    def work(n, fn):
        try:
            box[n] = fn(diags[n])
        except Exception as e:
            print(f"[sports] odds {n} crashed: {e}", flush=True)
            box[n] = None
    ths = [threading.Thread(target=work, args=(n, fn), daemon=True) for n, fn in srcs]
    for t in ths:
        t.start()
    t_end = _time.time() + 20
    for t in ths:
        t.join(max(0.1, t_end - _time.time()))
    res = None
    for n, _ in srcs:
        r = box.get(n)
        print(f"[sports] odds {away_ab}@{home_ab}: {n} {'hit' if r else 'no line'}", flush=True)
        if r and not res:
            res = r
        if diag is not None:
            diags[n]['hit'] = bool(r)
            diag[n] = diags[n]
    return res or {'none': True}


_DK_LEAGUE = {'nhl': '42133', 'nfl': '88808', 'nba': '42648', 'mlb': '84240', 'ncaaf': '87637', 'ncaab': '92483'}


def _odds_parse_draftkings(obj, away_nm, home_nm):
    """DraftKings sportscontent JSON: events[participants], markets[eventId], selections[marketId]."""
    def norm(x):
        return re.sub(r'[^a-z]', '', (x or '').lower())
    def num(v):
        return _odds_num(str(v).replace('\u2212', '-').replace('EVEN', '+100')) if v not in (None, '') else None
    la = norm((away_nm or '').split()[-1]) if away_nm else ''
    lh = norm((home_nm or '').split()[-1]) if home_nm else ''
    if not (la and lh) or not isinstance(obj, dict):
        return None
    for ev in obj.get('events') or []:
        parts = ev.get('participants') or []
        h = next((x for x in parts if (x.get('venueRole') or '').lower() == 'home'), None)
        a = next((x for x in parts if (x.get('venueRole') or '').lower() == 'away'), None)
        if not (h and a and norm(a.get('name')).endswith(la) and norm(h.get('name')).endswith(lh)):
            continue
        out = {'provider': 'DraftKings', 'awayML': None, 'homeML': None, 'total': None, 'spread': None, 'spreadTeam': None}
        mk = {m.get('id'): (m.get('name') or (m.get('marketType') or {}).get('name') or '').lower()
              for m in obj.get('markets') or [] if str(m.get('eventId')) == str(ev.get('id'))}
        for s in obj.get('selections') or []:
            mname = mk.get(s.get('marketId'))
            if mname is None:
                continue
            side = (s.get('outcomeType') or s.get('label') or '').lower()
            am = num((s.get('displayOdds') or {}).get('american'))
            if mname in ('moneyline', 'money line') and side in ('home', 'away') and am is not None:
                out[side + 'ML'] = int(am)
            elif mname in ('puck line', 'spread', 'run line', 'point spread') and side in ('home', 'away'):
                pt = num(s.get('points'))
                if pt is not None and pt < 0 and out['spread'] is None:
                    out['spread'], out['spreadTeam'] = pt, side
            elif mname == 'total' and side == 'over' and out['total'] is None:
                out['total'] = num(s.get('points'))
        if out['awayML'] is None and out['homeML'] is None and out['total'] is None:
            continue
        return out
    return None


def _odds_draftkings(lg, away_nm, home_nm):
    lid = _DK_LEAGUE.get(lg)
    if not lid:
        return None
    url = f"https://sportsbook-nash.draftkings.com/api/sportscontent/dkusnj/v1/leagues/{lid}"
    key = 'odds:' + url
    cached = _sports_cache_get(key, 300)
    obj = None
    if cached is not None:
        obj = json.loads(cached.decode('utf-8'))
    else:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": _ODDS_UA, "Accept": "application/json",
                                                       "Origin": "https://sportsbook.draftkings.com", "Referer": "https://sportsbook.draftkings.com/"})
            raw, _ct = _fetch_with_deadline(req, ssl_ctx, 10, 14)
            obj = json.loads(raw.decode('utf-8', 'replace'))
            _sports_cache_set(key, raw)
        except Exception as e:
            print(f"[sports] draftkings odds failed: {e}", flush=True)
            stale = _sports_cache_get_stale(key)
            obj = json.loads(stale.decode('utf-8')) if stale else None
    try:
        return _odds_parse_draftkings(obj, away_nm, home_nm)
    except Exception as e:
        print(f"[sports] draftkings parse failed: {e}", flush=True)
        return None


_BOVADA_PATH = {'nhl': 'hockey/nhl', 'nfl': 'football/nfl', 'nba': 'basketball/nba', 'mlb': 'baseball/mlb',
                'ncaaf': 'football/college-football', 'ncaab': 'basketball/college-basketball'}


def _odds_parse_bovada(data, away_ab, home_ab, away_nm, home_nm):
    """Bovada's public coupon JSON: [{events:[{competitors:[{name,home}], displayGroups:[{markets:[...]}]}]}]."""
    def norm(x):
        return re.sub(r'[^a-z]', '', (x or '').lower())
    def last(n):
        return norm((n or '').split()[-1]) if n else ''
    wa, wh = norm(away_nm), norm(home_nm)
    la, lh = last(away_nm), last(home_nm)
    for grp in (data if isinstance(data, list) else []):
        for ev in (grp.get('events') or []):
            comps = ev.get('competitors') or []
            home = next((c for c in comps if c.get('home')), None)
            away = next((c for c in comps if not c.get('home')), None)
            if not home or not away:
                continue
            hn, an = norm(home.get('name')), norm(away.get('name'))
            if not ((wa and wh and an == wa and hn == wh) or (la and lh and an.endswith(la) and hn.endswith(lh))):
                continue
            out = {'provider': 'Bovada', 'awayML': None, 'homeML': None, 'total': None, 'spread': None, 'spreadTeam': None}
            for dg in (ev.get('displayGroups') or []):
                for m in (dg.get('markets') or []):
                    per = m.get('period') or {}
                    if per.get('main') is False or (per.get('abbreviation') not in (None, 'G', 'M')):
                        continue
                    desc = (m.get('description') or '').lower()
                    for o in (m.get('outcomes') or []):
                        pr = o.get('price') or {}
                        typ = (o.get('type') or '').upper()
                        if desc == 'moneyline' and typ in ('A', 'H'):
                            v = _odds_num(str(pr.get('american', '')).replace('EVEN', '+100'))
                            if v is not None:
                                out['awayML' if typ == 'A' else 'homeML'] = int(v)
                        elif desc in ('puck line', 'point spread', 'runline', 'run line', 'spread') and typ in ('A', 'H'):
                            v = _odds_num(pr.get('handicap'))
                            if v is not None and v < 0 and out['spread'] is None:
                                out['spread'] = v
                                out['spreadTeam'] = 'away' if typ == 'A' else 'home'
                        elif desc == 'total' and typ == 'O' and out['total'] is None:
                            v = _odds_num(pr.get('handicap'))
                            if v is not None:
                                out['total'] = v
            if out['awayML'] is None and out['homeML'] is None and out['total'] is None:
                continue
            return out
    return None


def _odds_bovada(lg, away_ab, home_ab, away_nm, home_nm, diag=None):
    path = _BOVADA_PATH.get(lg)
    if not path:
        return None
    url = f"https://www.bovada.lv/services/sports/event/coupon/events/A/description/{path}?marketFilterId=def&preMatchOnly=true&lang=en"
    key = 'odds:' + url
    cached = _sports_cache_get(key, 300)
    data = None
    if cached is not None:
        data = json.loads(cached.decode('utf-8'))
    else:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": _ODDS_UA, "Accept": "application/json", "Referer": "https://www.bovada.lv/"})
            raw, _ct = _fetch_with_deadline(req, ssl_ctx, 10, 14)
            data = json.loads(raw.decode('utf-8', 'replace'))
            _sports_cache_set(key, raw)
        except Exception as e:
            print(f"[sports] bovada odds failed: {e}", flush=True)
            stale = _sports_cache_get_stale(key)
            data = json.loads(stale.decode('utf-8')) if stale else None
    try:
        evs = [ev for grp in (data if isinstance(data, list) else []) for ev in (grp.get('events') or [])]
        print(f"[sports] bovada: {type(data).__name__}, {len(evs)} event(s) in feed" + (f", e.g. {evs[0].get('description')!r}" if evs else ''), flush=True)
        if diag is not None:
            diag.update({'events': len(evs), 'sample': [e.get('description') for e in evs[:3]]})
        return _odds_parse_bovada(data, away_ab, home_ab, away_nm, home_nm)
    except Exception as e:
        print(f"[sports] bovada parse failed: {e}", flush=True)
        return None


# ═══════════════════════════════════════════════════════════
#  COLLEGE BASEBALL — NCAA stats + official NCAA rank (ESPN has no college-baseball stats)
#  Source: ncaa-api.henrygd.me (public wrapper of ncaa.com; limited to 5 requests/second -> everything is throttled + cached)
# ═══════════════════════════════════════════════════════════
_NCAA_API = "https://ncaa-api.henrygd.me"
_ncaa_http_lock = threading.Lock()
_ncaa_last = [0.0]
_ncaa_cache = {}
_ncaa_cache_lock = threading.Lock()

def _ncaa_get(path, ttl=3600):
    now = _time.time()
    with _ncaa_cache_lock:
        c = _ncaa_cache.get(path)
    if c and now - c[0] < ttl:
        return c[1]
    with _ncaa_http_lock:                       # throttle: <= ~4 requests / second across all threads
        wait = 0.26 - (_time.time() - _ncaa_last[0])
        if wait > 0:
            _time.sleep(wait)
        _ncaa_last[0] = _time.time()
        try:
            req = urllib.request.Request(_NCAA_API + path, headers={"User-Agent": _SPORTS_UAS[1], "Accept": "application/json"})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=15) as r:
                data = json.loads(r.read().decode("utf-8", "replace"))
        except Exception as e:
            if c:
                return c[1]                     # stale beats nothing
            raise
    with _ncaa_cache_lock:
        _ncaa_cache[path] = (_time.time(), data)
    return data

_ncaa_page_style = [None]
def _ncaa_page(path, pg, ttl=21600):
    """Page 1 is the bare path. For later pages the API's URL style is detected once (p2 / 2 / ?page=2) by checking
    that the reply says it is that page; returns the parsed JSON or None."""
    if pg <= 1:
        return _ncaa_get(path, ttl)
    styles = {"p": lambda: f"{path}/p{pg}", "n": lambda: f"{path}/{pg}", "q": lambda: f"{path}?page={pg}"}
    order = [_ncaa_page_style[0]] if _ncaa_page_style[0] else ["p", "n", "q"]
    for k in order:
        try:
            d = _ncaa_get(styles[k](), ttl)
        except Exception:
            continue
        try:
            if isinstance(d, dict) and int(d.get("page") or 0) == pg and d.get("data"):
                _ncaa_page_style[0] = k
                return d
        except Exception:
            pass
    return None

def _ncaa_group(cols, title):
    cs = set(cols)
    if "IP" in cs or "ERA" in cs:
        return "pitching"
    if cs & {"PO", "FPCT", "TC", "DP"} and not cs & {"AB", "BA"}:
        return "fielding"
    if cs & {"AB", "BA", "OBP", "SLG"}:
        return "batting"
    if re.search(r"earned run|era\b|innings|saves|whip|strikeouts per|hit batters|wild pitch|shutout|complete game|win-loss|winning pct|wins", title, re.I):
        return "pitching"
    if re.search(r"fielding|double play|putout|errors", title, re.I):
        return "fielding"
    return "batting"

_ncaa_stats = {"full": False, "individual": None, "team": None, "building": False, "progress": 0, "ts": 0.0, "err": ""}
_NCAA_IDS = {"individual": range(190, 262), "team": range(200, 282)}

def _ncaa_build_stats():
    """Probes the NCAA stat ids once (page 1 each, keeps the top 25 rows) and caches the whole result for 6 hours."""
    st = _ncaa_stats
    try:
        for kind, ids in _NCAA_IDS.items():
            cats = []
            for sid in ids:
                st["progress"] += 1
                try:
                    d = _ncaa_get(f"/stats/baseball/d1/current/{kind}/{sid}", 21600)
                except Exception:
                    continue
                rows = d.get("data") if isinstance(d, dict) else None
                if not rows or not isinstance(rows, list) or not isinstance(rows[0], dict):
                    continue
                cols = [k for k in rows[0].keys()]
                title = str(d.get("title") or "")
                cats.append({"id": sid, "title": title, "group": _ncaa_group(cols, title), "cols": cols,
                             "rows": list(rows), "pages": d.get("pages"), "updated": d.get("updated")})
            st[kind] = cats
        st["ts"] = _time.time()
        st["err"] = ""
        # phase 2: remaining pages of every stat (team windows need every qualifying player / team, not just the top 25)
        st["full"] = False
        for kind in ("individual", "team"):
            for c in st[kind]:
                pages = min(int(c.get("pages") or 1), 12)
                for pg in range(2, pages + 1):
                    d = _ncaa_page(f"/stats/baseball/d1/current/{kind}/{c['id']}", pg)
                    if not d:
                        break
                    c["rows"].extend(d.get("data") or [])
        st["full"] = True
        try:
            with open(_NCAA_DISK, "w", encoding="utf-8") as f:
                json.dump({"ts": _time.time(), "individual": st["individual"], "team": st["team"]}, f)
        except Exception as e:
            print(f"[ncaa] could not save cache: {e}")
    except Exception as e:
        st["err"] = str(e)[:200]
    finally:
        st["building"] = False

_NCAA_DISK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ncaa_baseball_cache.json")

def _ncaa_load_disk():
    """A proxy restart reuses the saved NCAA lists (up to 24h old) instead of re-downloading for a minute or two."""
    try:
        with open(_NCAA_DISK, "r", encoding="utf-8") as f:
            d = json.load(f)
        if _time.time() - float(d.get("ts", 0)) < 86400 and d.get("individual") and d.get("team"):
            _ncaa_stats.update(individual=d["individual"], team=d["team"], ts=float(d["ts"]), full=True)
            return True
    except Exception:
        pass
    return False

def _ncaa_stats_response(kind, top=0):
    st = _ncaa_stats
    if st[kind] is None and not st["building"]:
        _ncaa_load_disk()
    fresh = st[kind] is not None and _time.time() - st["ts"] < 21600
    if not fresh and not st["building"]:
        st["building"] = True; st["progress"] = 0
        threading.Thread(target=_ncaa_build_stats, daemon=True).start()
    total = sum(len(r) for r in _NCAA_IDS.values())
    if st[kind] is None:
        return {"loading": True, "progress": st["progress"], "total": total, "err": st["err"]}
    cats = st[kind]
    if top:
        cats = [dict(c, rows=c["rows"][:top]) for c in cats]
    return {"loading": False, "full": st.get("full", False), "cats": cats}

_NCAA_RANK_SLUGS = ["rpi", "ncaa-rpi", "ncaa-d1-baseball-rpi", "ncaa-tournament", "net", "ncaa-net"]
_ncaa_rank_cache = {"ts": 0.0, "data": None}

def _ncaa_rank_rows(d):
    out = []
    for r in (d.get("data") or []) if isinstance(d, dict) else []:
        if not isinstance(r, dict):
            continue
        lk = {str(k).lower(): v for k, v in r.items()}
        rank = lk.get("rank") or lk.get("current") or lk.get("rk")
        team = lk.get("school") or lk.get("team") or lk.get("name")
        try:
            rank = int(str(rank).strip().rstrip("T"))
        except Exception:
            continue
        if team:
            out.append({"rank": rank, "team": str(team).strip()})
    return out

def _ncaa_rank_response():
    now = _time.time()
    if _ncaa_rank_cache["data"] is not None and now - _ncaa_rank_cache["ts"] < 3600:
        return _ncaa_rank_cache["data"]
    tried = []
    for slug in _NCAA_RANK_SLUGS:
        try:
            ranks, pages = [], 1
            pg = 1
            while pg <= min(pages, 8):
                d = _ncaa_page(f"/rankings/baseball/d1/{slug}", pg, 3600)
                if d is None:
                    break
                pages = int(d.get("pages") or 1) if isinstance(d, dict) else 1
                ranks.extend(_ncaa_rank_rows(d))
                pg += 1
            if ranks:
                res = {"ok": True, "slug": slug, "name": (d.get("title") if isinstance(d, dict) else None) or "NCAA", "ranks": ranks}
                _ncaa_rank_cache.update(ts=now, data=res)
                return res
            tried.append(slug + ": empty")
        except Exception as e:
            tried.append(f"{slug}: {str(e)[:60]}")
    res = {"ok": False, "tried": tried, "ranks": []}
    _ncaa_rank_cache.update(ts=now - 3300, data=res)     # retry in ~5 minutes
    return res

def _sports_oppdiag(lg, tid):
    """/sports-oppdiag?league=nfl&id=19 -- which ESPN team-statistics source carries an OPPONENT block (for the football
    TEAM vs OPPONENTS view)? Reports status, size, top-level keys and how often the word 'opponent' appears."""
    import datetime
    from concurrent.futures import ThreadPoolExecutor
    path = _SPORTS_PATHS.get(lg)
    if not path:
        return json.dumps({"error": "unknown league"}).encode()
    sport, league = path.split("/", 1)
    yr = datetime.date.today().year
    urls = [f"{_SPORTS_SITE}/{path}/teams/{tid}/statistics",
            f"{_SPORTS_WEB}/common/v3/sports/{path}/teams/{tid}/statistics",
            f"{_SPORTS_WEB}/common/v3/sports/{path}/teams/{tid}/statistics?season={yr}&seasontype=2",
            f"https://sports.core.api.espn.com/v2/sports/{sport}/leagues/{league}/seasons/{yr}/types/2/teams/{tid}/statistics",
            f"https://sports.core.api.espn.com/v2/sports/{sport}/leagues/{league}/seasons/{yr-1}/types/2/teams/{tid}/statistics",
            f"https://sports.core.api.espn.com/v2/sports/{sport}/leagues/{league}/seasons/{yr}/types/2/teams/{tid}/opponent-statistics",
            f"{_SPORTS_WEB}/common/v3/sports/{path}/statistics/byteam?region=us&lang=en&limit=2"]
    def one(u):
        try:
            req = urllib.request.Request(u, headers={"User-Agent": _SPORTS_UAS[1], "Accept": "application/json"})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=12) as r:
                b = r.read(3000000).decode("utf-8", "replace")
            try:
                o = json.loads(b); keys = list(o.keys())[:15] if isinstance(o, dict) else type(o).__name__
            except Exception:
                keys = "not json"
            return {"url": u, "status": 200, "bytes": len(b), "top_keys": keys, "opponent_mentions": len(re.findall(r"opponent", b, re.I))}
        except Exception as e:
            return {"url": u, "error": str(e)[:120]}
    with ThreadPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(one, urls))
    return json.dumps({"results": res}, indent=1).encode("utf-8")

def _sports_cbbdiag():
    """/sports-cbbdiag -- probes every candidate college-baseball stats source FROM THIS MACHINE and reports
    HTTP status, size and a short sample, so the right source can be wired in from real evidence."""
    from concurrent.futures import ThreadPoolExecutor
    cb = "baseball/college-baseball"
    cands = [
        ("espn byathlete", f"{_SPORTS_WEB}/common/v3/sports/{cb}/statistics/byathlete?region=us&lang=en&limit=5"),
        ("espn byteam", f"{_SPORTS_WEB}/common/v3/sports/{cb}/statistics/byteam?region=us&lang=en&limit=5"),
        ("espn site team stats (Clemson 228)", f"{_SPORTS_SITE}/{cb}/teams/228/statistics"),
        ("espn core team stats", f"https://sports.core.api.espn.com/v2/sports/baseball/leagues/college-baseball/seasons/2026/types/2/teams/228/statistics"),
        ("espn site roster (Clemson)", f"{_SPORTS_SITE}/{cb}/teams/228/roster"),
        ("ncaa-api root", "https://ncaa-api.henrygd.me/"),
        ("ncaa-api baseball d1 individual", "https://ncaa-api.henrygd.me/stats/baseball/d1/current/individual/200"),
        ("ncaa-api baseball d1 team", "https://ncaa-api.henrygd.me/stats/baseball/d1/current/team/210"),
        ("ncaa-api rankings rpi", "https://ncaa-api.henrygd.me/rankings/baseball/d1/rpi"),
        ("ncaa-api rankings ncaa-rpi", "https://ncaa-api.henrygd.me/rankings/baseball/d1/ncaa-rpi"),
        ("ncaa-api rankings index", "https://ncaa-api.henrygd.me/rankings/baseball/d1"),
        ("baseball-reference register", "https://www.baseball-reference.com/register/college-baseball-stats.shtml"),
    ]
    def one(c):
        name, url = c
        try:
            req = urllib.request.Request(url, headers={"User-Agent": _SPORTS_UAS[1], "Accept": "application/json,text/html,*/*"})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=10) as r:
                b = r.read(400000)
                return {"source": name, "url": url, "status": r.status, "bytes": len(b), "sample": b[:300].decode("utf-8", "replace")}
        except Exception as e:
            return {"source": name, "url": url, "error": str(e)[:160]}
    with ThreadPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(one, cands))
    return json.dumps({"results": res}, indent=1).encode("utf-8")

def _sports_oddsdiag(lg, dates, away_nm='', home_nm=''):
    """/sports-oddsdiag?league=nhl&dates=20261211&awayname=New York Rangers&homename=Detroit Red Wings
    Runs the real odds lookup and reports, per source, the HTTP status, how many games the feed listed, a few game
    names, and whether it produced a line — so a miss can be traced to 'blocked' vs 'feed has no such game'."""
    away_nm = away_nm or 'New York Rangers'
    home_nm = home_nm or 'Detroit Red Wings'
    diag = {}
    res = _sports_odds(lg, '', '', away_nm, home_nm, dates, diag)
    return json.dumps({'asked': f"{away_nm} @ {home_nm} ({lg}, {dates or 'today'})", 'result': res, 'sources': diag}, indent=2).encode('utf-8')


# ---------------------------------------------------------------------------
# Short-lived response cache + single-flight for the two hottest endpoints
# (/futures-price and /yahoo). The dashboard polls every symbol every 15s, and when a
# poll cycle runs long the NEXT one starts on top of it -- so the proxy was computing the
# SAME symbol several times at once (each one 3-4 upstream Yahoo calls, plus a ~1MB quote-page
# scrape), which is what drove Yahoo to throttle and every request to slow down. Now identical
# requests that arrive while one is being computed WAIT for it and share the result, and a
# good result is reused for _RESP_TTL seconds (well under the 15s poll, so data is never a
# full poll stale). Only good responses are cached -- errors/empty results are never replayed.
# ---------------------------------------------------------------------------
_RESP_TTL = 8
_RESP_CACHE_MAX = 160
_resp_cache = {}            # path -> (stored_at, raw_http_response_bytes)
_resp_cache_lock = threading.Lock()
_resp_flight = {}           # path -> threading.Lock (one computation per path at a time)


def _resp_cache_get(key, ttl=_RESP_TTL):
    with _resp_cache_lock:
        hit = _resp_cache.get(key)
    if hit and _time.time() - hit[0] < ttl:
        return hit[1]
    return None


def _resp_cache_set(key, raw):
    now = _time.time()
    with _resp_cache_lock:
        _resp_cache[key] = (now, raw)
        if len(_resp_cache) > _RESP_CACHE_MAX:
            for k, v in sorted(_resp_cache.items(), key=lambda kv: kv[1][0])[:_RESP_CACHE_MAX // 2]:
                _resp_cache.pop(k, None)


def _resp_body(raw):
    i = raw.find(b'\r\n\r\n')
    return raw[i + 4:] if i >= 0 else b''


def _resp_ok(raw):
    return raw[:5] == b'HTTP/' and raw[8:12] == b' 200'


def _valid_futures_price(raw):
    """Cache only a real 200 JSON quote with a positive price."""
    try:
        if not _resp_ok(raw):
            return False
        d = json.loads(_resp_body(raw))
        return isinstance(d, dict) and isinstance(d.get('price'), (int, float)) and d['price'] > 0
    except Exception:
        return False


def _valid_yahoo_chart(raw):
    """Cache only a real 200 chart response that actually has a result."""
    try:
        if not _resp_ok(raw):
            return False
        d = json.loads(_resp_body(raw))
        res = d.get('chart', {}).get('result')
        return isinstance(res, list) and len(res) > 0 and bool(res[0])
    except Exception:
        return False


class ProxyHandler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=SERVE_DIR, **kwargs)

    def handle_one_request(self):
        # A browser that gives up on a slow request (timeout, refresh, tab change) closes its socket;
        # our reply then hits a dead pipe. That is normal and harmless, but it used to print a
        # ~30-line traceback per occurrence (twice for /yahoo, whose error path tried to send a 502
        # down the same dead socket) and buried the real errors in the terminal.
        try:
            super().handle_one_request()
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            self.close_connection = True

    def _serve_cached(self, handler, validate, ttl=_RESP_TTL):
        """Run `handler` (which writes a normal HTTP response to self.wfile) at most once per
        identical path at a time, and reuse a good result for `ttl` seconds."""
        key = self.path
        raw = _resp_cache_get(key, ttl)
        if raw is None:
            with _resp_cache_lock:
                flight = _resp_flight.setdefault(key, threading.Lock())
                if len(_resp_flight) > 500:
                    for k in [k for k, l in _resp_flight.items() if not l.locked() and k != key]:
                        _resp_flight.pop(k, None)
            got = flight.acquire(timeout=25)
            try:
                raw = _resp_cache_get(key, ttl) if got else None   # the leader may have just filled it
                if raw is None:
                    real_wfile, buf = self.wfile, io.BytesIO()
                    self.wfile = buf
                    try:
                        handler()
                    finally:
                        self.wfile = real_wfile
                    raw = buf.getvalue()
                    if raw and validate(raw):
                        _resp_cache_set(key, raw)
            finally:
                if got:
                    flight.release()
        if raw:
            self.wfile.write(raw)

    def do_GET(self):
        # Serve the dashboard directly at / and /monitor (explicit text/html — bypasses OS mime db)
        if self.path in ('/', '/monitor', '/monitor.html', '/index.html'):
            self.serve_dashboard()
            return
        # Path-style proxy: /proxy/http://hostname/path  (used for local miners + external APIs)
        if self.path.startswith("/proxy/http://") or self.path.startswith("/proxy/https://"):
            self.handle_path_proxy()
        elif self.path.startswith("/hashrate-history"):
            self.handle_hashrate_history()
        elif self.path.startswith("/network-hashrate"):
            self.handle_network_hashrate()
        elif self.path.startswith("/proxy?"):
            self.handle_query_proxy()
        elif self.path.startswith("/yahoo?"):
            self._serve_cached(self.handle_yahoo, _valid_yahoo_chart)
        elif self.path.startswith("/futures-price?"):
            self._serve_cached(self.handle_futures_price, _valid_futures_price)
        elif self.path.startswith("/debug-price?"):
            self.handle_debug_price()
        elif self.path.startswith("/quote?"):
            self.handle_quote()
        elif self.path.startswith("/news"):
            self.handle_news()
        elif self.path.startswith("/weather"):
            self.handle_weather()
        elif self.path.startswith("/geocode-search"):
            self.handle_geocode_search()
        elif self.path.startswith("/georelays"):
            self.handle_georelays()
        elif self.path.startswith("/mempool-mini"):
            self.handle_mempool_mini()
        elif self.path.startswith("/radar-meta"):
            self.handle_radar_meta()
        elif self.path.startswith("/radar-frame"):
            self.handle_radar_frame()
        elif self.path.startswith("/radar-basemap"):
            self.handle_radar_basemap()
        elif self.path.startswith("/radar-future-meta"):
            self.handle_radar_future_meta()
        elif self.path.startswith("/radar-future-frame"):
            self.handle_radar_future_frame()
        elif self.path.startswith("/reader?"):
            self.handle_reader()
        elif self.path.startswith("/financials"):
            self.handle_financials()
        elif self.path.startswith("/primal-stats"):
            self.handle_primal_stats()
            return
        elif self.path.startswith("/primal-notes"):
            self.handle_primal_notes()
            return
        elif self.path.startswith("/sports-"):
            self.handle_sports()
        elif self.path.startswith("/asset-news"):
            self.handle_asset_news()
        elif self.path == "/miners":
            self.handle_miners_get()
        elif self.path.startswith("/ogp?"):
            self.handle_ogp()
        elif self.path.startswith("/article-preview?"):
            self.handle_article_preview()
        else:
            super().do_GET()

    def do_POST(self):
        if self.path == "/miners":
            self.handle_miners_post()
        else:
            self.send_error(404)

    def do_OPTIONS(self):
        self.send_response(200)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.end_headers()

    MINERS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "miners.json")

    def json_response(self, data):
        """Send a JSON response with correct Content-Length to prevent keep-alive stream corruption."""
        body = json.dumps(data).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cache-Control", "no-store, no-cache, must-revalidate")
        self.send_header("Pragma", "no-cache")
        self.end_headers()
        self.wfile.write(body)

    def serve_dashboard(self):
        """Serve monitor.html with an explicit text/html content type — never relies on OS mime db."""
        html_path = os.path.join(SERVE_DIR, "monitor.html")
        try:
            with open(html_path, "rb") as f:
                body = f.read()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-cache")
            self.end_headers()
            self.wfile.write(body)
        except FileNotFoundError:
            # NOTE: http.server's send_error() encodes the message as Latin-1.
            # Non-Latin-1 characters (em dashes, curly quotes, etc.) make
            # send_error() itself raise UnicodeEncodeError mid-response,
            # which kills the connection and shows the browser an empty
            # response instead of a real 404 page. Keep this message
            # plain-ASCII only.
            self.send_error(404, "monitor.html not found - make sure it's in the same folder as proxy.py")

    def handle_miners_get(self):
        try:
            if os.path.exists(self.MINERS_FILE):
                with open(self.MINERS_FILE) as f:
                    data = f.read()
            else:
                data = "[]"
        except Exception:
            data = "[]"
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(data.encode())

    def handle_miners_post(self):
        try:
            length = int(self.headers.get("Content-Length", 0))
            body = self.rfile.read(length)
            miners = json.loads(body)
            # Write atomically: a concurrent GET (handle_miners_get, running
            # on its own thread — this server is a ThreadingHTTPServer) can
            # land in the middle of a plain `open(path,"w")`, which truncates
            # the file to empty the instant it's opened, before json.dump has
            # written anything back. A GET landing in that window would read
            # an empty/partial file. The client already tolerates a failed or
            # unparseable /miners response by keeping its existing in-memory
            # miner list (see loadMinersFromServer's catch block), so this
            # specific race was never observed to actually wipe the miner
            # list client-side — but it's still a real, cheaply-avoided race
            # on the file itself (found while investigating a related report
            # of miners briefly appearing disconnected). Standard fix: write
            # to a temp file in the same directory, then atomically replace
            # the real file — a reader can only ever see the fully-old or
            # fully-new content, never a partial write.
            fd, tmp_path = tempfile.mkstemp(
                dir=os.path.dirname(self.MINERS_FILE) or ".",
                prefix=".miners.", suffix=".tmp"
            )
            try:
                with os.fdopen(fd, "w") as f:
                    json.dump(miners, f)
                os.replace(tmp_path, self.MINERS_FILE)
            except Exception:
                try: os.unlink(tmp_path)
                except OSError: pass
                raise
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(b'{"ok":true}')
        except Exception as e:
            self.send_error(500, str(e))

    def handle_path_proxy(self):
        """Handle /proxy/http://host/path — used by miner fetches and BTC hashrate APIs."""
        target = self.path[len("/proxy/"):]
        parsed = urlparse(target)
        netloc = parsed.netloc

        # Allow private/local IPs for miners
        is_local = bool(
            re.match(r'^192\.168\.\d+\.\d+(:\d+)?$', netloc) or
            re.match(r'^10\.\d+\.\d+\.\d+(:\d+)?$', netloc) or
            re.match(r'^172\.(1[6-9]|2\d|3[01])\.\d+\.\d+(:\d+)?$', netloc) or
            re.match(r'^(localhost|127\.\d+\.\d+\.\d+)(:\d+)?$', netloc)
        )
        is_allowed = any(netloc == o or netloc.endswith('.' + o) for o in ALLOWED_ORIGINS)

        if not is_local and not is_allowed:
            # /proxy/ path only listens on 127.0.0.1 — open to all domains (needed for Nostr CDNs/avatars)
            pass

        # mempool.space's hashrate/difficulty endpoints get hit repeatedly in
        # short windows (spark poll + modal open + tab switches) — serve from
        # cache when we have a fresh copy instead of re-hitting mempool.space
        # every time. Hashrate history is daily-candle data and gets a long
        # TTL; difficulty-adjustment stays short since it's the live reading.
        is_mempool_history = netloc == "mempool.space" and "/api/v1/mining/hashrate/" in target
        is_mempool_stats = is_mempool_history or (
            netloc == "mempool.space" and "/api/v1/difficulty-adjustment" in target
        )
        if is_mempool_stats:
            ttl = _HASHRATE_HISTORY_TTL if is_mempool_history else _MEMPOOL_CACHE_TTL
            cached = _mempool_cache_get(target, ttl)
            if cached:
                data, ct, src = cached
                self.send_response(200)
                self.send_header("Content-Type", ct)
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("X-Hashrate-Source", src)
                self.end_headers()
                self.wfile.write(data)
                return

        try:
            # Detect if this is an image/video request and use appropriate headers.
            # Extension/keyword match covers the common case, but a lot of Nostr
            # media (Primal/blossom-style CDNs especially) is served from a bare
            # content hash with NO file extension and no 'image'/'media' keyword
            # in the path at all, e.g. https://blossom.primal.net/<sha256>. Those
            # were falling into the JSON-API branch below and picking up
            # Accept: application/json plus a Referer of https://mempool.space/ —
            # a combination some media hosts silently reject, which showed up as
            # images/videos that simply never rendered (no visible error, since
            # the client's onerror just falls through to the raw URL).
            target_no_qs = target.lower().split('?')[0]
            target_host = netloc.split(':')[0].lower()
            KNOWN_JSON_API_HOSTS = {
                'mempool.space', 'api.blockchair.com',
                'blockchain.info', 'api.blockchain.info',
            }
            is_image = target_no_qs.endswith(('.jpg','.jpeg','.png','.gif','.webp','.svg','.avif')) or \
                       any(h in target.lower() for h in ('image','avatar','picture','pfp','media'))
            is_video = target_no_qs.endswith(('.mp4','.mov','.webm','.m4v'))
            # Not a recognized JSON API and not a local device (miner) — most
            # likely a media blob served without a helpful extension/keyword.
            is_media_by_exclusion = (
                not is_image and not is_video and not is_local
                and target_host not in KNOWN_JSON_API_HOSTS
                and '/api/' not in target.lower()
                and not target_no_qs.endswith('.json')
            )
            if is_image or is_video or is_media_by_exclusion:
                hdrs = {
                    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
                    "Accept": "image/avif,image/webp,image/apng,image/*,video/*,*/*;q=0.8",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Referer": "https://www.google.com/",
                    "Sec-Fetch-Dest": "image",
                    "Sec-Fetch-Mode": "no-cors",
                    "Sec-Fetch-Site": "cross-site",
                }
            else:
                hdrs = {
                    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
                    "Accept": "application/json,text/plain,*/*",
                    "Accept-Language": "en-US,en;q=0.9",
                }
                # The mempool.space Referer was previously sent to EVERY non-image
                # target — including miners, blockchair, blockchain.info, and LNURL
                # callback hosts, none of which want mempool.space as their Referer.
                # Only mempool.space itself gets it now.
                if target_host == 'mempool.space':
                    hdrs["Referer"] = "https://mempool.space/"
            req = urllib.request.Request(target, headers=hdrs)
            ctx = ssl_ctx if target.startswith("https://") else None
            # Local network devices (miners) may respond slowly.
            # IMPORTANT: urlopen's timeout= is per-socket-operation and does NOT
            # bound a stalled/dribbling connection — _fetch_with_deadline does.
            # That stall, not "the budget being too small", was the source of
            # the browser's "The operation was aborted." errors.
            fetch_timeout = 12 if is_local else 14
            if is_mempool_stats:
                # Single attempt with a hard 10s wall-clock deadline. If
                # mempool.space is throttling us, a retry just waits again —
                # the stale cache below is the real safety net.
                try:
                    data, ct = _fetch_with_deadline(req, ctx, 10, 10)
                except Exception as e:
                    print(f"[mempool] {target} failed ({e}) — serving stale cache if available")
                    stale = _mempool_cache_get_stale(target)
                    if stale:
                        sdata, sct, ssrc = stale
                        self.send_response(200)
                        self.send_header("Content-Type", sct)
                        self.send_header("Access-Control-Allow-Origin", "*")
                        self.send_header("X-Hashrate-Source", "stale-cache")
                        self.end_headers()
                        self.wfile.write(sdata)
                        return
                    raise
                _mempool_cache_set(target, data, ct, "mempool.space")
            else:
                try:
                    data, ct = _fetch_with_deadline(req, ctx, fetch_timeout, 20)
                except (urllib.error.URLError, TimeoutError) as e:
                    # One retry, for local (miner) and external requests alike.
                    # Local miners are on the LAN and a failure is almost
                    # always a transient Wi-Fi/ARP/DHCP blip rather than the
                    # miner actually being down — retrying once here avoids
                    # reporting a miner "offline" (and the client recording a
                    # fake 0 H/s sample) for a hiccup that clears in well
                    # under a second.
                    print(f"Path proxy retry for {target} after: {e}")
                    retry_timeout = 4 if is_local else 8
                    data, ct = _fetch_with_deadline(req, ctx, retry_timeout, 10)
            self.send_response(200)
            self.send_header("Content-Type", ct)
            self.send_header("Access-Control-Allow-Origin", "*")
            if is_mempool_stats:
                self.send_header("X-Hashrate-Source", "mempool.space")
            self.end_headers()
            self.wfile.write(data)
        except Exception as e:
            print(f"Path proxy error for {target}: {e}")
            # send_error() encodes the message as Latin-1 — keep it ASCII-only
            self.send_error(502, str(e).encode("ascii", "replace").decode("ascii"))

    def handle_hashrate_history(self):
        """
        GET /hashrate-history?span=1w|1m|3m|6m|1y|2y|3y|4y|10y|24h

        One reliable endpoint for the BTC network hashrate chart. Order:
          1. Fresh cache (6h TTL — this is daily-candle data)
          2. mempool.space, with a hard 10s wall-clock deadline
          3. blockchain.info hash-rate chart (normalized to mempool's shape)
          4. Stale cache of any age
          5. 502

        mempool.space has no 4y/10y series, so those spans skip straight to
        blockchain.info. The response always uses mempool.space's shape
        ({hashrates: [{timestamp, avgHashrate}], ...}) so the client doesn't
        care which source answered; X-Hashrate-Source says which one did.
        """
        qs = parse_qs(urlparse(self.path).query)
        span = qs.get('span', ['1w'])[0]
        if span not in _HASHRATE_WINDOWS:
            self.send_error(400, "unknown span - use one of: " + ",".join(_HASHRATE_WINDOWS))
            return

        cache_key = f"hashrate-history:{span}"
        cached = _mempool_cache_get(cache_key, _HASHRATE_HISTORY_TTL)
        if cached:
            data, ct, src = cached
            self._send_hashrate(data, ct, src)
            return

        hdrs = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
            "Accept": "application/json,*/*",
        }

        # ── Source 1: mempool.space (native spans only) ──
        if span in _MEMPOOL_SPANS:
            try:
                url = f"{_MEMPOOL_BASE}/api/v1/mining/hashrate/{span}"
                req = urllib.request.Request(url, headers=hdrs)
                data, ct = _fetch_with_deadline(req, ssl_ctx if url.startswith("https://") else None, 10, 10)
                d = json.loads(data)
                if not d.get("hashrates"):
                    raise ValueError("empty hashrates in mempool.space response")
                # DIAGNOSTIC (v2.9.53): log the actual point count mempool.space
                # served for this span. Added after a report of the watchlist/
                # modal hashrate chart rendering as a near-straight 2-point line
                # for a 1w span — this response was accepted here (non-empty,
                # so the check above passed) with no visibility into HOW sparse
                # it actually was. mempool.space's own docs are ambiguous about
                # whether the 1w hashrate endpoint is always hourly-resolution,
                # so this makes it observable directly rather than inferred:
                # if this ever again shows a suspiciously low count (single or
                # low double digits) for a 1w/1m span, that confirms the sparse
                # response is coming from mempool.space itself, not something
                # proxy.py or the client is doing to it.
                print(f"[hashrate-history] mempool.space {span}: served {len(d.get('hashrates', []))} pts", flush=True)
                _mempool_cache_set(cache_key, data, ct, "mempool.space")
                self._send_hashrate(data, ct, "mempool.space")
                return
            except Exception as e:
                print(f"[hashrate-history] mempool.space {span} failed: {e} — trying blockchain.info", flush=True)

        # ── Source 2: blockchain.info charts (also the only source for 4y/10y) ──
        try:
            window = _HASHRATE_WINDOWS[span]
            ts_param = next(tp for lim, tp in _BLOCKCHAIN_TIMESPANS if window <= lim)
            url = f"{_BLOCKCHAIN_BASE}/charts/hash-rate?timespan={ts_param}&format=json"
            req = urllib.request.Request(url, headers=hdrs)
            data, ct = _fetch_with_deadline(req, ssl_ctx if url.startswith("https://") else None, 10, 12)
            d = json.loads(data)
            vals = d.get("values") or []
            unit = (d.get("unit") or "").lower()
            mult = 1e12 if "th/s" in unit else (1e9 if "gh/s" in unit else 1.0)
            cutoff = int(_time.time()) - window - 86400  # one day of slack for chart edges
            pts = [{"timestamp": int(v["x"]), "avgHashrate": v["y"] * mult}
                   for v in vals if v.get("x") and v.get("y") and v["x"] >= cutoff]
            if not pts:
                raise ValueError("no points in blockchain.info response")
            out = json.dumps({"hashrates": pts, "difficulty": [], "source": "blockchain.info"}).encode("utf-8")
            print(f"[hashrate-history] {span}: served {len(pts)} pts from blockchain.info fallback", flush=True)
            _mempool_cache_set(cache_key, out, "application/json", "blockchain.info")
            self._send_hashrate(out, "application/json", "blockchain.info")
            return
        except Exception as e:
            print(f"[hashrate-history] blockchain.info {span} failed: {e}", flush=True)

        # ── Source 3: stale cache of any age — old data beats no data ──
        stale = _mempool_cache_get_stale(cache_key)
        if stale:
            data, ct, src = stale
            print(f"[hashrate-history] {span}: all live sources failed — serving stale cache", flush=True)
            self._send_hashrate(data, ct, "stale-cache")
            return

        self.send_error(502, "all hashrate sources unavailable")

    def _send_hashrate(self, data, ct, source):
        self.send_response(200)
        self.send_header("Content-Type", ct)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("X-Hashrate-Source", source)
        self.end_headers()
        self.wfile.write(data)

    def handle_network_hashrate(self):
        """
        GET /network-hashrate

        One canonical "current BTC network hashrate" reading (H/s) for the
        whole dashboard — watchlist row, ticker item, and chart modal all
        display THIS number, so they can never disagree with each other.

        Response: {"hashrate": <H/s float>, "source": "...", "ts": <unix>}
        X-Hashrate-Source header mirrors the source (or "stale-cache").

        Order:
          1. Fresh cache (2 min TTL — this is a live reading, not candles)
          2. mempool.space /api/v1/mining/hashrate/24h -> currentHashrate,
             falling back to the latest daily candle average.
             NOTE: /api/v1/difficulty-adjustment no longer returns
             currentHashrate (mempool.space removed the field) — the old
             client-side chain keyed off it and silently fell through to
             worse sources.
          3. blockchair /bitcoin/stats -> data.hashrate_24h
             (a STRING in H/s; hashrate_mean_1h does not exist)
          4. blockchain.info charts/hash-rate latest daily point
             (/q/hashrate is NOT used: it currently reads ~25% below
             blockchain.info's own chart data and appears unmaintained)
          5. Stale cache of any age
          6. 502
        """
        cache_key = "network-hashrate:current"
        cached = _mempool_cache_get(cache_key, _NETWORK_HASHRATE_TTL)
        if cached:
            data, ct, src = cached
            self._send_hashrate(data, ct, src)
            return

        hdrs = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
            "Accept": "application/json,*/*",
        }

        def _emit(val, source):
            out = json.dumps({
                "hashrate": float(val),
                "source": source,
                "ts": int(_time.time()),
            }).encode("utf-8")
            _mempool_cache_set(cache_key, out, "application/json", source)
            print(f"[network-hashrate] {val/1e18:.2f} EH/s from {source}", flush=True)
            self._send_hashrate(out, "application/json", source)

        # ── Source 1: mempool.space ──
        try:
            url = f"{_MEMPOOL_BASE}/api/v1/mining/hashrate/24h"
            req = urllib.request.Request(url, headers=hdrs)
            data, _ct = _fetch_with_deadline(req, ssl_ctx if url.startswith("https://") else None, 10, 10)
            d = json.loads(data)
            val = d.get("currentHashrate")
            if not val or val <= 0:
                hrs = d.get("hashrates") or []
                val = hrs[-1].get("avgHashrate") if hrs else None
            if not val or val <= 0:
                raise ValueError("no currentHashrate in mempool.space response")
            _emit(val, "mempool.space")
            return
        except Exception as e:
            print(f"[network-hashrate] mempool.space failed: {e} — trying blockchair", flush=True)

        # ── Source 2: blockchair (hashrate_24h is a string, H/s) ──
        try:
            url = "https://api.blockchair.com/bitcoin/stats"
            req = urllib.request.Request(url, headers=hdrs)
            data, _ct = _fetch_with_deadline(req, ssl_ctx, 10, 10)
            d = json.loads(data)
            val = float((d.get("data") or {}).get("hashrate_24h") or 0)
            if val <= 0:
                raise ValueError("missing hashrate_24h in blockchair response")
            _emit(val, "blockchair")
            return
        except Exception as e:
            print(f"[network-hashrate] blockchair failed: {e} — trying blockchain.info", flush=True)

        # ── Source 3: blockchain.info chart, latest daily point ──
        try:
            url = f"{_BLOCKCHAIN_BASE}/charts/hash-rate?timespan=30days&format=json"
            req = urllib.request.Request(url, headers=hdrs)
            data, _ct = _fetch_with_deadline(req, ssl_ctx if url.startswith("https://") else None, 10, 12)
            d = json.loads(data)
            vals = d.get("values") or []
            unit = (d.get("unit") or "").lower()
            mult = 1e12 if "th/s" in unit else (1e9 if "gh/s" in unit else 1.0)
            if not vals or not vals[-1].get("y"):
                raise ValueError("no points in blockchain.info response")
            _emit(vals[-1]["y"] * mult, "blockchain.info")
            return
        except Exception as e:
            print(f"[network-hashrate] blockchain.info failed: {e}", flush=True)

        # ── Source 4: stale cache of any age — old data beats no data ──
        stale = _mempool_cache_get_stale(cache_key)
        if stale:
            data, ct, src = stale
            print("[network-hashrate] all live sources failed — serving stale cache", flush=True)
            self._send_hashrate(data, ct, "stale-cache")
            return

        self.send_error(502, "all network hashrate sources unavailable")

    def handle_query_proxy(self):
        """Handle /proxy?url=https://... (query-param style)"""
        qs = parse_qs(urlparse(self.path).query)
        target = qs.get("url", [None])[0]
        if not target:
            self.send_error(400, "Missing url parameter")
            return
        parsed = urlparse(target)
        if not any(parsed.netloc.endswith(o) for o in ALLOWED_ORIGINS):
            self.send_error(403, f"Domain not allowed: {parsed.netloc}")
            return
        try:
            req = urllib.request.Request(target, headers={
                "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
                "Accept": "application/json,text/xml,application/xml,*/*",
                "Accept-Language": "en-US,en;q=0.9",
            })
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=10) as resp:
                data = resp.read()
                ct = resp.headers.get("Content-Type", "application/json")
            self.send_response(200)
            self.send_header("Content-Type", ct)
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(data)
        except Exception as e:
            self.send_error(502, str(e))

    def handle_futures_price(self):
        """
        Returns live price + % change for any symbol (indices, stocks, ETFs).
        For index symbols: switches to futures when the regular market is closed.
        For stocks/ETFs: uses Yahoo pre/post market prices during extended hours.
        ALWAYS returns a valid JSON response — never a 502 or empty result.
        """
        import json as _json

        FUTURES_MAP = {
            '^GSPC': 'ES=F',   # S&P 500 -> E-mini S&P 500 futures
            '^IXIC': 'NQ=F',   # Nasdaq Composite -> E-mini Nasdaq-100 futures
            '^DJI':  'YM=F',   # Dow Jones -> E-mini Dow futures
            '^RUT':  'RTY=F',  # Russell 2000 -> E-mini Russell futures
            '^NYA':  'ES=F',
            '^FTSE': 'ES=F',
            '^N225': 'NQ=F',
        }

        # Symbols that trade continuously (24/7 or near-24/7) and should NEVER
        # be labeled PRE or POST — NYSE clock guards don't apply to them.
        # Commodity/financial futures (=F), bond yields (^TNX, ^TYX), VIX, crypto.
        # For these: always trust Yahoo's marketState and use regularMarketPrice directly.
        CONTINUOUS_SYMS = {'^TNX', '^TYX', '^VIX', '^FTSE', '^N225'}

        qs = parse_qs(urlparse(self.path).query)
        symbol = qs.get('symbol', [''])[0]
        if not symbol:
            self.send_error(400, 'Missing symbol'); return

        # Commodity/financial futures: any symbol ending in =F (GC=F, SI=F, CL=F, NG=F, etc.)
        is_continuous = (symbol in CONTINUOUS_SYMS or symbol.endswith('=F') or
                         symbol.endswith('-USD') or symbol.endswith('-USDT'))

        futures_sym = FUTURES_MAP.get(symbol)
        # Continuous symbols never use futures routing — they ARE their own live price
        if is_continuous:
            futures_sym = None

        HDR = {
            'User-Agent': 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36',
            'Accept': 'application/json',
            'Referer': 'https://finance.yahoo.com',
        }

        def _et_session_windows():
            """
            Compute NYSE session boundaries as UTC timestamps using the wall-clock ET time.
            Rolls back through weekends AND NYSE holidays to the most recent actual
            trading day, so candle extraction correctly identifies that day's real
            post-market candles (4-8 PM ET) instead of searching a day with no trades.
            """
            from datetime import datetime as _dt, timezone as _tz, timedelta as _td
            now_utc = _dt.now(_tz.utc)
            # Proper DST: second Sunday in March → first Sunday in November
            y = now_utc.year
            dst_s = _dt(y, 3, 8, 7, 0, tzinfo=_tz.utc) + _td(days=(6 - _dt(y, 3, 8).weekday()) % 7)
            dst_e = _dt(y, 11, 1, 6, 0, tzinfo=_tz.utc) + _td(days=(6 - _dt(y, 11, 1).weekday()) % 7)
            et_off = _td(hours=-4) if dst_s <= now_utc < dst_e else _td(hours=-5)
            now_et = now_utc + et_off
            # BUG FIX: midnight–4:00 AM ET on a normal weekday is still the
            # OVERNIGHT CARRY of LAST NIGHT's session, not the start of today's
            # own pre-market window. The old logic only rolled ref_et back on
            # Sat/Sun, so e.g. at Tuesday 1:00 AM it left ref_et = Tuesday,
            # making 'regular_close'/'post_close' Tuesday 4–8 PM ET — both still
            # ~15-19 hours in the FUTURE relative to "now". The candle-window
            # loop below then searches for post-market candles in a window that
            # hasn't happened yet, finds nothing, and the price silently falls
            # back to the plain regular-session close instead of last night's
            # real post-market print. Roll back to the prior trading day first
            # whenever we're in that dead zone, THEN apply the existing
            # Sat/Sun→Friday rollback on the result.
            ref_et = now_et
            if ref_et.hour < 4:          # 12:00am–3:59am ET → still last night
                ref_et = ref_et - _td(days=1)
            # HOLIDAY FIX (2026-09-08): the rollback below used to check only
            # Sat(5)/Sun(6) — a NYSE holiday landing on a weekday (Labor Day,
            # Thanksgiving, etc.) was left un-rolled-back, so ref_et stayed on
            # the holiday itself. The candle-window loop a few lines below
            # this function then searched for "today's" (the holiday's)
            # pre/post-market candles, which don't exist — no trading
            # happened — so it silently found nothing and fell all the way
            # through to the plain last-close fallback, mislabeling the
            # badge PRE instead of correctly carrying Friday's real
            # post-market print as POST. Reported: VXUS/STRK (and similar
            # ETFs/preferred stocks) showing PRE on Labor Day instead of
            # carrying their real last post-market close. Use the same NYSE
            # trading-day calendar the wall-clock REGULAR/PRE/POST decision
            # above already uses (_is_nyse_trading_day) instead of a bare
            # weekday check, so this rolls back through ANY number of
            # consecutive non-trading days (a holiday, a holiday adjacent to
            # a weekend, etc.), not just a plain Saturday/Sunday.
            while not _is_nyse_trading_day(ref_et.date()):
                ref_et = ref_et - _td(days=1)
            # Midnight of the reference trading day in ET, expressed as UTC
            midnight_et = _dt(ref_et.year, ref_et.month, ref_et.day, tzinfo=_tz.utc) - et_off
            # Next trading day after ref_et (skips the weekend), used to widen
            # the "post-market" candle window all the way to the next
            # pre-market open instead of a hard 8:00 PM cutoff. If Yahoo's
            # public chart feed does carry any later overnight prints (e.g.
            # Blue Ocean ATS ticks folded into the same 1m candle stream),
            # this lets them be picked up as live extended-hours data instead
            # of being discarded; if it doesn't, this window simply stays
            # empty past 8 PM and behavior is unchanged.
            next_day = ref_et + _td(days=1)
            while not _is_nyse_trading_day(next_day.date()):
                next_day = next_day + _td(days=1)
            next_midnight_et = _dt(next_day.year, next_day.month, next_day.day, tzinfo=_tz.utc) - et_off
            # 23/5: previous trading day's 4:00pm close. Candles from there up to today's
            # 4:00am pre_open are the post-market + OVERNIGHT session that just ended; once
            # ref_et has rolled to "today" (>=4am) they'd otherwise fall in no window.
            prev_day = ref_et - _td(days=1)
            while not _is_nyse_trading_day(prev_day.date()):
                prev_day = prev_day - _td(days=1)
            prev_midnight_et = _dt(prev_day.year, prev_day.month, prev_day.day, tzinfo=_tz.utc) - et_off
            return {
                'prev_close':    (prev_midnight_et + _td(hours=16, minutes=0)).timestamp(),
                'pre_open':      (midnight_et + _td(hours=4,  minutes=0)).timestamp(),
                'regular_open':  (midnight_et + _td(hours=9,  minutes=30)).timestamp(),
                'regular_close': (midnight_et + _td(hours=16, minutes=0)).timestamp(),
                'post_close':    (next_midnight_et + _td(hours=4, minutes=0)).timestamp(),
                'now_et_str':    now_et.strftime('%H:%M'),
            }

        def fetch_v8_chart(sym, include_pre_post=True):
            """
            Use v8 chart API (no crumb/cookie needed).
            includePrePost=true fetches extended-hours candle data.
            Try query2 first (no rate-limit enforcement), then query1.

            Pre/post prices extracted from OHLCV candle timestamps (most reliable).
            Session boundaries always derived from wall-clock ET, never first-candle timestamp —
            this fixes ETFs/preferred stocks with zero pre-market volume (VXUS, STRK, etc.)
            where the first candle is from the previous regular session.
            """
            ipp = 'true' if include_pre_post else 'false'
            # Use 1m interval + range=2d for stocks/ETFs:
            #   - 1m gives finer granularity so sparse pre-market ticks aren't skipped
            #   - range=2d guarantees today's pre-market candles exist even when Yahoo's
            #     range=1d window begins at the regular open for low-volume ETFs
            # Futures/indices use 2m+1d (Yahoo caps 1m data for those symbols).
            is_futures_or_index = sym.endswith('=F') or sym.startswith('^')
            interval    = '2m' if is_futures_or_index else '1m'
            # Futures/indices: use 5d on weekends so Sunday session candles are included
            # (range=1d on Saturday/Sunday only covers that day — no futures trade then).
            # Weekdays: 1d is fine. Stocks/ETFs always use 2d for pre-market coverage.
            from datetime import datetime as _dt2, timezone as _tz2, timedelta as _td2
            _now_utc = _dt2.now(_tz2.utc)
            _y = _now_utc.year
            _ds = _dt2(_y,3,8,7,0,tzinfo=_tz2.utc)+_td2(days=(6-_dt2(_y,3,8).weekday())%7)
            _de = _dt2(_y,11,1,6,0,tzinfo=_tz2.utc)+_td2(days=(6-_dt2(_y,11,1).weekday())%7)
            _et_off = _td2(hours=-4) if _ds <= _now_utc < _de else _td2(hours=-5)
            _dow = (_now_utc + _et_off).weekday()  # 5=Sat, 6=Sun
            _is_weekend = (_dow >= 5)
            if is_futures_or_index:
                chart_range = '5d' if _is_weekend else '1d'
            elif not include_pre_post:
                chart_range = '1d'
            else:
                chart_range = '2d'
            for host in ('query2.finance.yahoo.com', 'query1.finance.yahoo.com'):
                try:
                    url = (
                        f"https://{host}/v8/finance/chart/{sym}"
                        f"?interval={interval}&range={chart_range}&includePrePost={ipp}"
                    )
                    req = urllib.request.Request(url, headers=HDR)
                    with urllib.request.urlopen(req, context=ssl_ctx, timeout=10) as r:
                        data = _json.loads(r.read())
                    result = data.get('chart', {}).get('result', [{}])[0]
                    meta = result.get('meta', {})
                    reg_price  = meta.get('regularMarketPrice') or 0
                    prev_close = meta.get('chartPreviousClose') or meta.get('previousClose') or 0
                    # Timestamp (unix seconds) of when reg_price was actually struck.
                    # Critical for once-a-day-priced assets (mutual funds): their NAV
                    # doesn't update until well after the 4pm ET close, so without this
                    # we can't tell "today's close" apart from "still showing yesterday's
                    # close because today's NAV hasn't posted yet".
                    mkt_time   = meta.get('regularMarketTime') or 0
                    # Compute pct ourselves from chartPreviousClose — same baseline the chart uses.
                    # Yahoo's regularMarketChangePercent can use a different prev close than
                    # chartPreviousClose (e.g. after weekends or data delays), causing the
                    # watchlist % to diverge from the 1D chart's Change stat.
                    reg_pct    = ((reg_price - prev_close) / prev_close * 100) if prev_close else 0
                    mkt_state  = meta.get('marketState', 'UNKNOWN')

                    if not reg_price:
                        continue  # no data at all, try other host

                    # Once-a-day-priced assets (mutual funds) have no real minute-level
                    # data, so the interval=1m request above often gets served meta that's
                    # stale relative to what Yahoo actually has posted. Detect "basically no
                    # real candles came back" and re-fetch with a plain daily interval.
                    #
                    # BUG FIX: this same daily-bar re-derivation is ALSO required for every
                    # normal, liquid stock/ETF request — not just sparse-candle ones. We
                    # request range=2d (so today's pre-market candles exist even for
                    # low-volume names), but Yahoo's meta.chartPreviousClose for a 2-day
                    # window is the close BEFORE the window starts — i.e. TWO trading days
                    # ago, not yesterday. For a liquid symbol like MSTR that never triggers
                    # the <5-candle branch, this silently made prev_close (and therefore
                    # every %-change derived from it, in every market session) off by a
                    # full trading day. Always re-derive prevClose from actual calendar-
                    # dated daily bars whenever chart_range == '2d', not only when candles
                    # are sparse.
                    _candle_count = len(result.get('timestamp') or [])
                    if _candle_count < 5 or chart_range == '2d':
                        try:
                            # BUG FIX: range=5d was frequently returning only ONE daily bar
                            # for sparsely-charted mutual funds (Yahoo's chart API just has
                            # thin history for these symbols). With only 1 bar available,
                            # there's nothing to use as a distinct previous close, so the
                            # logic below was forced to compare reg_price to itself — a
                            # second, different source of the exact-0% bug. range=1mo
                            # reliably returns enough trading days for a real comparison.
                            daily_url = f"https://{host}/v8/finance/chart/{sym}?interval=1d&range=1mo&includePrePost=false"
                            req_d = urllib.request.Request(daily_url, headers=HDR)
                            with urllib.request.urlopen(req_d, context=ssl_ctx, timeout=10) as rd:
                                ddata = _json.loads(rd.read())
                            dresult = ddata.get('chart', {}).get('result', [{}])[0]
                            dmeta   = dresult.get('meta', {})
                            d_reg_price = dmeta.get('regularMarketPrice') or 0

                            # DO NOT trust dmeta['chartPreviousClose']/['previousClose'] — for
                            # this mutual fund, that field has been independently confirmed
                            # wrong on the v8 chart API, quoteSummary, AND v7 quote, all
                            # returning the SAME wrong value. That means Yahoo's own
                            # "previousClose" metadata is stale for this symbol/asset class,
                            # not that any one of our requests is malformed. Instead, derive
                            # previous close ourselves from the actual daily bars: find which
                            # bar (by real calendar date, in the exchange's own timezone) is
                            # "today", and take the close immediately before it. This can't be
                            # thrown off by a metadata field lagging behind reality.
                            d_ts = dresult.get('timestamp') or []
                            d_closes = ((dresult.get('indicators', {})
                                                 .get('quote', [{}])[0]
                                                 .get('close')) or [])
                            # BUG FIX: `.get('gmtoffset', -14400)` only falls back to -14400
                            # when the key is MISSING — if Yahoo returns it as explicit
                            # `null` (plausible for mutual funds, which have no real
                            # exchange/session info), gmtoffset ends up None instead. That
                            # then throws inside _local_date's `ts + gmtoffset` below, which
                            # gets silently swallowed by this block's `except Exception`,
                            # leaving prev_close/reg_price at their original — wrong,
                            # 0%-producing — values. Explicitly coalesce None too.
                            gmtoffset = dmeta.get('gmtoffset')
                            if gmtoffset is None:
                                gmtoffset = -14400  # seconds; assume ET (EDT) if Yahoo gives us nothing
                            bars = [(t, c) for t, c in zip(d_ts, d_closes) if t is not None and c is not None]

                            # BUG FIX: Yahoo sometimes serves the SAME closing price for
                            # consecutive daily bars of a thinly-traded mutual fund (a
                            # forward-filled/placeholder "today" row before the next NAV
                            # posts, or a stale duplicate), but with tiny float32-vs-float64
                            # rounding noise between the two copies — e.g. 265.88 vs
                            # 265.8800048828125. That's a ~4.9e-6 absolute difference, which
                            # slipped past the old exact-equality checks (< 1e-6) below, so
                            # the duplicate got used as a fake "distinct" previous close and
                            # produced a silent, wrong -0.00% instead of yesterday's real
                            # move. Use a relative tolerance instead of a near-zero absolute
                            # one so near-duplicates are recognized as "the same price" too.
                            _REL_EPS = 1e-4  # ~0.01% — comfortably wider than float32 noise,
                                              # comfortably narrower than any real daily move
                            def _same_price(a, b):
                                if not a or not b:
                                    return False
                                return abs(a - b) <= max(abs(a), abs(b)) * _REL_EPS

                            d_prev_close = 0
                            if bars:
                                from datetime import datetime as _dt3, timezone as _tz3
                                def _local_date(ts):
                                    return _dt3.fromtimestamp(ts + gmtoffset, tz=_tz3.utc).date()
                                today_local = _local_date(_dt3.now(_tz3.utc).timestamp())
                                last_bar_date = _local_date(bars[-1][0])
                                # BUG FIX: once-a-day-priced assets (mutual funds) don't get a
                                # fresh intraday tick beyond their daily bars — the "current"
                                # price IS the most recent daily bar's close. The old logic
                                # assumed that whenever the last bar wasn't dated "today", the
                                # live reg_price must be a fresher price the chart hadn't caught
                                # up to yet, and used that same last bar as prevClose — but for
                                # mutual funds reg_price VS bars[-1] are the same value, so
                                # comparing them always yielded exactly 0% change. Detect that
                                # case (reg_price matches the last bar almost exactly) and step
                                # back for prevClose, same as the "dated today" branch below —
                                # that gives the most recent actual day-over-day move, which is
                                # what "today's return" should show until the next NAV posts.
                                _reg_is_last_bar = _same_price(d_reg_price, bars[-1][1])
                                # Start just before whichever bar represents "today"/"current",
                                # then scan further back past any near-duplicate closes (the
                                # placeholder/forward-filled rows described above) until we hit
                                # a genuinely distinct price — that's the real previous close.
                                start_idx = len(bars) - (2 if (last_bar_date == today_local or _reg_is_last_bar) else 1)
                                idx = start_idx
                                while idx >= 0:
                                    candidate = bars[idx][1]
                                    if candidate and not _same_price(candidate, d_reg_price):
                                        d_prev_close = candidate
                                        break
                                    idx -= 1
                                # else: every bar we have is a near-duplicate of the current
                                # price (or there weren't enough bars) — leave d_prev_close at
                                # 0 below rather than fabricate a 0% move from a duplicate.

                            if d_reg_price and d_prev_close:
                                _reason = (f"only {_candle_count} intraday candles" if _candle_count < 5
                                           else f"range={chart_range} meta.chartPreviousClose is pre-window, not pre-today")
                                print(f"[v8] {sym}: {_reason} — "
                                      f"using date-derived daily close: price {reg_price}->{d_reg_price} "
                                      f"prev {prev_close}->{d_prev_close} (was meta-trusted value "
                                      f"{dmeta.get('chartPreviousClose') or dmeta.get('previousClose')})")
                                reg_price  = d_reg_price
                                prev_close = d_prev_close
                                mkt_time   = dmeta.get('regularMarketTime') or mkt_time
                                reg_pct    = (reg_price - prev_close) / prev_close * 100
                        except Exception as ex:
                            print(f"[v8] {sym}: daily cross-check failed: {ex}")

                    candle_pre_price  = 0
                    candle_post_price = 0
                    candle_pre_pct    = 0
                    candle_post_pct   = 0
                    candle_pre_ts     = 0   # unix ts of the candle that produced candle_pre_price
                    candle_post_ts    = 0   # unix ts of the candle that produced candle_post_price

                    if include_pre_post:
                        try:
                            timestamps = result.get('timestamp') or []
                            closes = (result.get('indicators', {})
                                      .get('quote', [{}])[0]
                                      .get('close') or [])
                            if timestamps and closes:
                                win = _et_session_windows()
                                pre_open_utc      = win['pre_open']
                                regular_open_utc  = win['regular_open']
                                regular_close_utc = win['regular_close']
                                post_close_utc    = win['post_close']

                                # Walk all candles, recording last valid close per window.
                                last_ts = 0
                                last_cl = 0
                                prev_close_utc = win['prev_close']
                                carry_price = 0   # last print of the session that ended at today's 4am pre_open
                                carry_ts    = 0
                                for ts, cl in zip(timestamps, closes):
                                    if cl is None or cl <= 0:
                                        continue
                                    last_ts = ts
                                    last_cl = cl
                                    if pre_open_utc <= ts < regular_open_utc:
                                        candle_pre_price = cl
                                        candle_pre_ts    = ts
                                    elif regular_close_utc <= ts < post_close_utc:
                                        candle_post_price = cl
                                        candle_post_ts    = ts
                                    elif prev_close_utc <= ts < pre_open_utc:
                                        carry_price = cl
                                        carry_ts    = ts

                                # KEY FIX: for ETFs/preferred stocks (VXUS, STRK) Yahoo's
                                # range=2d response often covers only YESTERDAY — today's
                                # pre/post candles haven't been written yet. But Yahoo DOES
                                # update meta.regularMarketPrice in real-time to the current
                                # traded price regardless of session.
                                #
                                # Yahoo also returns marketState=None in chart meta for many
                                # ETFs/preferred stocks even during extended hours, so we use
                                # the wall-clock session windows instead of mkt_state.
                                import time as _time
                                now_ts = _time.time()
                                clock_in_pre  = pre_open_utc      <= now_ts < regular_open_utc
                                clock_in_post = regular_close_utc <= now_ts < post_close_utc
                                # 23/5: 4:00am-first pre-market print — keep showing last night's
                                # real last print (night session, or 8pm post) instead of dropping to
                                # yesterday's regular close. Tagged by the session it was struck in
                                # (see _ts_in_night_session in the PRE-carry branch).
                                if candle_post_price == 0 and carry_price and clock_in_pre:
                                    candle_post_price = carry_price
                                    candle_post_ts    = carry_ts
                                # Use regularMarketPrice as pre-market fallback when:
                                # (a) it has moved away from prev_close, OR
                                # (b) Yahoo itself reports marketState=PRE — meaning it IS
                                #     the live pre-market price even if it coincidentally equals
                                #     yesterday's close (e.g. STRK with light pre-market volume).
                                if candle_pre_price == 0 and clock_in_pre and reg_price and prev_close and (reg_price != prev_close or mkt_state == 'PRE'):
                                    candle_pre_price = reg_price
                                    candle_pre_ts    = mkt_time or now_ts
                                    print(f"[v8-candles] {sym}: using meta.regularMarketPrice={reg_price:.4f} as PRE price (no today candles yet, mkt_state={mkt_state})")
                                if candle_post_price == 0 and clock_in_post and reg_price and prev_close and reg_price != prev_close:
                                    candle_post_price = reg_price
                                    candle_post_ts    = mkt_time or now_ts
                                    print(f"[v8-candles] {sym}: using meta.regularMarketPrice={reg_price:.4f} as POST price (no today candles yet)")

                                if candle_pre_price and prev_close:
                                    candle_pre_pct = (candle_pre_price - prev_close) / prev_close * 100
                                if candle_post_price and prev_close:
                                    candle_post_pct = (candle_post_price - prev_close) / prev_close * 100

                                print(f"[v8-candles] {sym}: ET={win['now_et_str']} state={mkt_state} "
                                      f"candles={len(timestamps)} last={last_ts}({last_cl:.4f}) "
                                      f"pre={candle_pre_price:.4f}@{candle_pre_ts} post={candle_post_price:.4f}@{candle_post_ts}")
                        except Exception as ex:
                            print(f"[futures-price] candle extraction failed for {sym}: {ex}")

                    # Candle-derived prices beat meta fields (candles are tick-accurate).
                    # NOTE: meta.preMarketPrice/postMarketPrice carry no timestamp of their
                    # own from Yahoo, so when we fall back to them (candle_*_ts is 0) we use
                    # mkt_time (regularMarketTime) as the best available estimate — better
                    # than claiming "right now" when we don't actually know.
                    final_pre_price  = candle_pre_price  or meta.get('preMarketPrice')  or 0
                    final_pre_ts     = candle_pre_ts if candle_pre_price else (mkt_time or 0)
                    final_post_price = candle_post_price or meta.get('postMarketPrice') or 0
                    final_post_ts    = candle_post_ts if candle_post_price else (mkt_time or 0)

                    # BUG FIX: never trust Yahoo's raw meta.preMarketChangePercent /
                    # meta.postMarketChangePercent fields. Yahoo computes those against
                    # *today's* regularMarketPrice (i.e. "how much has it moved since the
                    # regular close"), not against prev_close ("total change from yesterday's
                    # close") like every other pct in this app and like the watchlist/chart
                    # are labeled to show. Falling back to them (which happened whenever
                    # candle_pre_pct/candle_post_pct came out 0 — common for choppy,
                    # thinly-candled post-market data) silently swapped in a number
                    # answering a different question, which could even flip the sign
                    # relative to the displayed price. Always derive pct ourselves from
                    # the final price vs prev_close so price and pct are always consistent.
                    final_pre_pct  = ((final_pre_price  - prev_close) / prev_close * 100) if (final_pre_price  and prev_close) else 0
                    final_post_pct = ((final_post_price - prev_close) / prev_close * 100) if (final_post_price and prev_close) else 0

                    print(f"[v8] {sym}: state={mkt_state} reg={reg_price:.4f} "
                          f"pre_meta={meta.get('preMarketPrice') or 0:.4f} pre_candle={candle_pre_price:.4f} "
                          f"post_meta={meta.get('postMarketPrice') or 0:.4f} post_candle={candle_post_price:.4f}")

                    return {
                        'regularMarketPrice':         reg_price,
                        'postMarketPrice':            final_post_price,
                        'postMarketChangePercent':    final_post_pct,
                        'postMarketTime':              final_post_ts,
                        'preMarketPrice':             final_pre_price,
                        'preMarketChangePercent':     final_pre_pct,
                        'preMarketTime':               final_pre_ts,
                        'regularMarketPreviousClose': prev_close,
                        'regularMarketChangePercent': reg_pct,
                        'marketState':                mkt_state,
                        'regularMarketTime':          mkt_time,
                    }
                except Exception as ex:
                    print(f"[futures-price] v8 {host} failed for {sym}: {ex}")

            # ── LAST-RESORT FALLBACK: the interval=1m/2d request above failed or
            # returned reg_price=0 on BOTH hosts. This happens for mutual funds
            # that have no true intraday quotes at all — Yahoo sometimes errors
            # out (rather than returning a sparse-but-valid candle set) when asked
            # for 1-minute data on these symbols, which meant we never reached the
            # daily-bar cross-check above and fell through to a stale/0%-producing
            # value pulled from quoteSummary elsewhere in this file. Retry using
            # ONLY a plain daily chart (which mutual funds always support) and
            # derive price/prevClose from calendar-dated daily bars, exactly like
            # the low-candle-count branch above.
            for host in ('query2.finance.yahoo.com', 'query1.finance.yahoo.com'):
                try:
                    daily_url = f"https://{host}/v8/finance/chart/{sym}?interval=1d&range=10d&includePrePost=false"
                    req_d = urllib.request.Request(daily_url, headers=HDR)
                    with urllib.request.urlopen(req_d, context=ssl_ctx, timeout=10) as rd:
                        ddata = _json.loads(rd.read())
                    dresult = ddata.get('chart', {}).get('result', [{}])[0]
                    dmeta   = dresult.get('meta', {})
                    d_reg_price = dmeta.get('regularMarketPrice') or 0
                    if not d_reg_price:
                        continue
                    gmtoffset = dmeta.get('gmtoffset')
                    if gmtoffset is None:
                        gmtoffset = -14400
                    d_ts     = dresult.get('timestamp') or []
                    d_closes = ((dresult.get('indicators', {})
                                         .get('quote', [{}])[0]
                                         .get('close')) or [])
                    bars = [(t, c) for t, c in zip(d_ts, d_closes) if t is not None and c is not None]
                    if not bars:
                        continue
                    from datetime import datetime as _dt5, timezone as _tz5
                    def _local_date5(ts):
                        return _dt5.fromtimestamp(ts + gmtoffset, tz=_tz5.utc).date()
                    today_local   = _local_date5(_dt5.now(_tz5.utc).timestamp())
                    last_bar_date = _local_date5(bars[-1][0])
                    reg_is_last_bar = abs(d_reg_price - bars[-1][1]) < 1e-6
                    if (last_bar_date == today_local or reg_is_last_bar) and len(bars) >= 2:
                        d_prev_close = bars[-2][1]
                    else:
                        d_prev_close = bars[-1][1]
                    if not d_prev_close:
                        continue
                    pct = (d_reg_price - d_prev_close) / d_prev_close * 100
                    print(f"[v8-daily-fallback] {sym}: 1m/2d chart unavailable on both hosts — "
                          f"derived from pure daily bars: price={d_reg_price} prev={d_prev_close} pct={pct:+.2f}%")
                    return {
                        'regularMarketPrice':         d_reg_price,
                        'postMarketPrice':            0,
                        'postMarketChangePercent':    0,
                        'preMarketPrice':             0,
                        'preMarketChangePercent':     0,
                        'regularMarketPreviousClose': d_prev_close,
                        'regularMarketChangePercent': pct,
                        'marketState':                dmeta.get('marketState') or 'REGULAR',
                        'regularMarketTime':          dmeta.get('regularMarketTime') or 0,
                    }
                except Exception as ex:
                    print(f"[v8-daily-fallback] {sym}: {host} failed: {ex}")
            return {}

        def fetch_quoteSummary(sym):
            """
            Yahoo /v10/finance/quoteSummary?modules=price — more reliable than v7/quote
            for pre/post market prices of ETFs and preferred stocks.

            Yahoo's chart API (v8) only populates meta.preMarketPrice for symbols with
            ACTIVE pre-market trading (MSTR, TSLA, etc.). For low-volume ETFs (VXUS)
            and preferred stocks (STRK) it returns 0 even when trades did occur.
            quoteSummary/price uses a different pricing engine and populates these fields
            for a much wider set of symbols. No crumb required from home/local IPs.
            """
            try:
                url = (f'https://query2.finance.yahoo.com/v10/finance/quoteSummary/{sym}'
                       f'?modules=price&includePrePost=true&corsDomain=finance.yahoo.com')
                data = None
                try:
                    data = _yahoo_crumb_get_json(url, timeout=8)   # authenticated: carries overnight fields
                except Exception as _cex:
                    print(f"[quoteSummary] {sym}: crumb request failed ({_cex}); trying plain request")
                if data is None:
                    req = urllib.request.Request(url, headers=HDR)
                    with urllib.request.urlopen(req, context=ssl_ctx, timeout=8) as r:
                        data = _json.loads(r.read())
                price = (data.get('quoteSummary', {})
                             .get('result', [{}])[0]
                             .get('price', {}))
                if not price:
                    return {}
                def _val(key):
                    v = price.get(key)
                    if isinstance(v, dict):
                        return v.get('raw') or 0
                    return v or 0
                result = {
                    'regularMarketPrice':         _val('regularMarketPrice'),
                    'regularMarketPreviousClose': _val('regularMarketPreviousClose'),
                    'regularMarketChangePercent': _val('regularMarketChangePercent'),
                    'preMarketPrice':             _val('preMarketPrice'),
                    'preMarketChangePercent':     _val('preMarketChangePercent'),
                    'postMarketPrice':            _val('postMarketPrice'),
                    'postMarketChangePercent':    _val('postMarketChangePercent'),
                    'marketState':                price.get('marketState', 'UNKNOWN'),
                    'regularMarketTime':          _val('regularMarketTime'),
                    # 23/5: Yahoo's own "Overnight" quote (Cboe BOATS / Nasdaq overnight session)
                    'overnightMarketPrice':       _val('overnightMarketPrice'),
                    'overnightMarketTime':        _val('overnightMarketTime'),
                }
                print(f"[quoteSummary] {sym}: state={result['marketState']} "
                      f"pre={result['preMarketPrice']:.4f} post={result['postMarketPrice']:.4f}")
                return result
            except Exception as ex:
                print(f"[quoteSummary] {sym} failed: {ex}")
            return {}

        def fetch_stooq(sym):
            """
            Stooq provides real-time/delayed quotes for futures via a simple CSV endpoint.
            Symbol mapping: ES=F -> @ES.US, NQ=F -> @NQ.US etc.
            Returns dict with regularMarketPrice and regularMarketPreviousClose.
            """
            STOOQ_MAP = {
                'ES=F': '@ES.US', 'NQ=F': '@NQ.US', 'YM=F': '@YM.US',
                'RTY=F': '@RTY.US', 'GC=F': '@GC.US', 'CL=F': '@CL.US',
            }
            stooq_sym = STOOQ_MAP.get(sym)
            if not stooq_sym:
                return {}
            try:
                url = f"https://stooq.com/q/l/?s={stooq_sym}&f=sd2t2ohlcvn"
                req = urllib.request.Request(url, headers={
                    'User-Agent': 'Mozilla/5.0',
                    'Accept': 'text/csv',
                })
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=8) as r:
                    text = r.read().decode('utf-8', errors='replace')
                # CSV: Symbol,Date,Time,Open,High,Low,Close,Volume,Name
                lines = [l.strip() for l in text.strip().splitlines() if l.strip()]
                if len(lines) >= 2:
                    parts = lines[1].split(',')
                    if len(parts) >= 7:
                        close = float(parts[6]) if parts[6] not in ('N/D', '') else 0
                        open_ = float(parts[3]) if parts[3] not in ('N/D', '') else 0
                        if close > 0:
                            # NOTE: on weekends, open_ is the Sunday-reopen price, not Friday close.
                            # We tag prev as 0 here so the caller's fut_prev fallback logic will
                            # use base_prev (the index's Friday close) instead — much more accurate.
                            from datetime import datetime as _dt
                            _is_weekday = _dt.now().weekday() < 5
                            prev_approx = open_ if _is_weekday else 0
                            print(f"[Stooq] {sym} ({stooq_sym}): {close} open={open_} prev_approx={prev_approx}")
                            return {
                                'regularMarketPrice': close,
                                'regularMarketPreviousClose': prev_approx,
                                'marketState': 'REGULAR',
                            }
            except Exception as ex:
                print(f"[futures-price] Stooq failed for {sym}: {ex}")
            return {}

        def send_result(result):
            out = _json.dumps(result).encode()
            self.send_response(200)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Access-Control-Allow-Origin', '*')
            self.end_headers()
            self.wfile.write(out)

        # --- Fetch base symbol AND futures in parallel (all using v8, no crumb needed) ---
        import threading
        base = {}
        fut_data = {}

        def fetch_v7_quote(sym):
            """
            Yahoo v7/finance/quote — last-resort fallback only.
            Frequently requires crumb+cookie; often returns empty results.
            quoteSummary/price (above) is preferred for pre/post prices.
            """
            fields = (
                'regularMarketPrice,regularMarketPreviousClose,regularMarketChangePercent,'
                'preMarketPrice,preMarketChangePercent,'
                'postMarketPrice,postMarketChangePercent,marketState,'
                'overnightMarketPrice,overnightMarketTime,overnightMarketChangePercent'
            )
            try:
                url = f'https://query2.finance.yahoo.com/v7/finance/quote?symbols={sym}&fields={fields}'
                data = None
                try:
                    data = _yahoo_crumb_get_json(url, timeout=8)   # authenticated: carries overnight fields
                except Exception as _cex:
                    print(f"[v7] {sym}: crumb request failed ({_cex}); trying plain request")
                if data is None:
                    req = urllib.request.Request(url, headers=HDR)
                    with urllib.request.urlopen(req, context=ssl_ctx, timeout=6) as r:
                        data = _json.loads(r.read())
                result = data.get('quoteResponse', {}).get('result', [])
                if result:
                    q = result[0]
                    return {
                        'regularMarketPrice':         q.get('regularMarketPrice') or 0,
                        'regularMarketPreviousClose': q.get('regularMarketPreviousClose') or 0,
                        'regularMarketChangePercent': q.get('regularMarketChangePercent') or 0,
                        'preMarketPrice':             q.get('preMarketPrice') or 0,
                        'preMarketChangePercent':     q.get('preMarketChangePercent') or 0,
                        'postMarketPrice':            q.get('postMarketPrice') or 0,
                        'postMarketChangePercent':    q.get('postMarketChangePercent') or 0,
                        'overnightMarketPrice':       q.get('overnightMarketPrice') or 0,
                        'overnightMarketTime':        q.get('overnightMarketTime') or 0,
                        'marketState':                q.get('marketState', 'UNKNOWN'),
                    }
            except Exception:
                pass
            return {}

        def fetch_base():
            nonlocal base
            # Run v8 chart, quoteSummary, and v7 quote in parallel.
            # Priority for pre/post prices (highest to lowest):
            #   1. v8 candle-derived prices  (tick-accurate, when candles exist)
            #   2. quoteSummary/price        (reliable for ETFs & preferred stocks)
            #   3. v8 meta.preMarketPrice    (often 0 for low-volume symbols)
            #   4. v7 quote                  (deprecated, often fails without auth)
            v8_result  = {}
            qs_result  = {}
            v7_result  = {}
            import threading as _thr
            t_v8 = _thr.Thread(target=lambda: v8_result.update(fetch_v8_chart(symbol, include_pre_post=True) or {}))
            t_qs = _thr.Thread(target=lambda: qs_result.update(fetch_quoteSummary(symbol) or {}))
            # v7 is a last-resort source that can take 8s+6s on its own (crumb attempt then a
            # plain retry). It used to be joined with no deadline, so one slow v7 call held the
            # WHOLE quote hostage past the browser's timeout. It now writes to its own box, is a
            # daemon thread, and is only waited on for 7s; if it hasn't finished we simply carry
            # on without it (v8 + quoteSummary already cover every field it would fill in).
            v7_box = {}
            t_v7 = _thr.Thread(daemon=True, target=lambda: v7_box.update(fetch_v7_quote(symbol) or {}))
            t_v8.start(); t_qs.start(); t_v7.start()
            t_v8.join(); t_qs.join(); t_v7.join(7)
            if not t_v7.is_alive():
                v7_result = dict(v7_box)

            # Start with v8 as the base (has reg price + candle-derived pre/post)
            base = v8_result.copy() if v8_result else {}

            # Layer in quoteSummary for pre/post prices it catches that candles miss
            # (ETFs with sparse volume, preferred stocks, recently-listed tickers)
            for src in (qs_result, v7_result):
                if not src:
                    continue
                src_label = 'v7' if src is v7_result else 'qs'
                src_state = src.get('marketState', 'UNKNOWN') or 'UNKNOWN'
                # More current marketState from any source wins
                if src_state != 'UNKNOWN':
                    if base.get('marketState', 'UNKNOWN') == 'UNKNOWN':
                        base['marketState'] = src_state
                # Fill in missing pre/post prices (never override a good candle value)
                for field in ('preMarketPrice', 'preMarketChangePercent',
                              'postMarketPrice', 'postMarketChangePercent'):
                    if not base.get(field) and src.get(field):
                        base[field] = src[field]
                        print(f"[fetch_base] {symbol}: filled {field}={src[field]:.4f} from {src_label}")
                # quoteSummary/v7 don't give us a genuine tick timestamp for their
                # pre/post prices — if we just borrowed one of those fields above,
                # make sure we don't leave a stale/zero *Time value claiming it's
                # from v8's candle extraction. Best honest estimate is this
                # source's own regularMarketTime.
                # 23/5 overnight price (+ its real timestamp) from whichever source carries it
                for field in ('overnightMarketPrice', 'overnightMarketTime'):
                    if not base.get(field) and src.get(field):
                        base[field] = src[field]
                        print(f"[fetch_base] {symbol}: filled {field}={src[field]} from {src_label}")
                if base.get('preMarketPrice') and not base.get('preMarketTime') and src.get('regularMarketTime'):
                    base['preMarketTime'] = src['regularMarketTime']
                if base.get('postMarketPrice') and not base.get('postMarketTime') and src.get('regularMarketTime'):
                    base['postMarketTime'] = src['regularMarketTime']
                # NOTE: quoteSummary's own regularMarketChangePercent/PreviousClose is
                # deliberately NOT trusted here anymore. It was tried as the authoritative
                # source, but for mutual funds it returns the SAME stale previousClose as the
                # v8 chart meta — confirming Yahoo's own "previousClose" field lags for this
                # asset class across every endpoint, not just one. base's regularMarketChangePercent
                # (from fetch_v8_chart, now date-derived from actual daily bars rather than any
                # Yahoo meta field) is more trustworthy and is left untouched here.
                # Fill reg price if v8 failed entirely
                if not base.get('regularMarketPrice') and src.get('regularMarketPrice'):
                    base['regularMarketPrice'] = src['regularMarketPrice']
                if not base.get('regularMarketPreviousClose') and src.get('regularMarketPreviousClose'):
                    base['regularMarketPreviousClose'] = src['regularMarketPreviousClose']
                if not base.get('regularMarketTime') and src.get('regularMarketTime'):
                    base['regularMarketTime'] = src['regularMarketTime']
                # STRK / low-volume preferred stock fix:
                # Yahoo's preMarketPrice field is 0 for these symbols even in both v8 and
                # quoteSummary. But quoteSummary DOES return the correct live price in
                # regularMarketPrice when marketState=PRE. Synthesize preMarketPrice from it.
                if (not base.get('preMarketPrice')
                        and src_state == 'PRE'
                        and src.get('regularMarketPrice')
                        and src.get('regularMarketPreviousClose')
                        and src['regularMarketPrice'] != src['regularMarketPreviousClose']):
                    synth = src['regularMarketPrice']
                    prev  = src['regularMarketPreviousClose']
                    base['preMarketPrice'] = synth
                    base['preMarketChangePercent'] = (synth - prev) / prev * 100
                    base['preMarketTime'] = src.get('regularMarketTime') or 0
                    base['marketState'] = 'PRE'
                    print(f"[fetch_base] {symbol}: synthesised preMarketPrice={synth:.4f} "                          f"from {src_label}.regularMarketPrice (state=PRE, prev={prev:.4f})")

        def fetch_fut():
            nonlocal fut_data
            if not futures_sym: return
            # v8 with includePrePost=true gives us the live overnight/weekend futures price
            fut_data = fetch_v8_chart(futures_sym, include_pre_post=True)
            # If v8 returned nothing or 0 price, try Stooq as backup
            if not fut_data.get('regularMarketPrice'):
                stooq = fetch_stooq(futures_sym)
                if stooq.get('regularMarketPrice'):
                    fut_data = stooq

        t1 = threading.Thread(target=fetch_base)
        t2 = threading.Thread(target=fetch_fut)
        t1.start(); t2.start()
        t1.join(); t2.join()

        market_state = base.get('marketState', 'UNKNOWN')
        base_price   = base.get('regularMarketPrice') or 0
        base_prev    = base.get('regularMarketPreviousClose') or 0
        base_pct     = base.get('regularMarketChangePercent') or (
            ((base_price - base_prev) / base_prev * 100) if base_prev else 0
        )
        post_price = base.get('postMarketPrice') or 0
        post_time  = base.get('postMarketTime') or 0    # unix ts price was actually struck (0 = unknown)
        pre_price  = base.get('preMarketPrice') or 0
        pre_time   = base.get('preMarketTime') or 0
        # BUG FIX: don't trust base.get('postMarketChangePercent')/('preMarketChangePercent')
        # here. Those can originate from Yahoo's raw quoteSummary/v7 fields (computed vs
        # today's regularMarketPrice, not vs prev_close) via the field-by-field fill-in
        # above, and — because price and pct are filled in independently per source — the
        # price shown could even come from one source while its pct came from another.
        # Always recompute both from the FINAL price vs base_prev here, at a single choke
        # point, so price and pct are guaranteed to agree and use the same "vs previous
        # close" baseline as everything else in the app.
        post_pct = ((post_price - base_prev) / base_prev * 100) if (post_price and base_prev) else 0
        pre_pct  = ((pre_price  - base_prev) / base_prev * 100) if (pre_price  and base_prev) else 0
        # POST-MARKET/OVERNIGHT DISPLAY PCT: the PRE/POST badge is meant to show
        # "how has the price moved THIS session" — for post-market/overnight that
        # means since the regular session's own close, not since the previous
        # day's close. (Yahoo's own "Overnight" quote does the same: it shows
        # +0.54% measured off today's 4pm close, not off yesterday's close.)
        # Using base_prev here instead — as post_pct above still does — produces
        # a technically-correct "since yesterday" number that visually looks like
        # the opposite sign/magnitude of what every other source shows next to a
        # POST/overnight quote, which reads as "wrong" even though the math is
        # sound. Kept as a SEPARATE variable (not touching post_pct/base_prev)
        # because 'prev' is still sent as base_prev to the client for portfolio
        # day-change and chart-baseline math elsewhere, which correctly wants
        # the true previous-trading-day close, not today's close.
        post_pct_vs_close = ((post_price - base_price) / base_price * 100) if (post_price and base_price) else 0
        # When this regularMarketPrice/PreviousClose pair was actually struck.
        # For once-a-day-priced assets (mutual funds) this can lag well behind
        # "now" even after the market has closed for the day — see asOf usage below.
        as_of      = base.get('regularMarketTime') or 0
        # Futures live price — v8 with includePrePost=true gives overnight data
        fut_price  = fut_data.get('regularMarketPrice') or 0
        fut_prev   = (fut_data.get('regularMarketPreviousClose') or
                      base_prev or 0)
        print(f"[extended-price] {symbol}: market_state={market_state} base_price={base_price} "
              f"post_price={post_price} pre_price={pre_price} fut_price={fut_price} "
              f"fut_sym={futures_sym}")

        # ── CONTINUOUS / ALWAYS-ON SYMBOLS ───────────────────────────────────────
        # Commodity futures (GC=F, SI=F, CL=F…), crypto (BTC-USD…), bond yields (^TNX…),
        # and VIX trade continuously or are index-derived. NYSE clock doesn't apply.
        # Always return regularMarketPrice with no PRE/POST badge.
        # hasExtendedData=False so sparkline never requests includePrePost.
        if is_continuous and base_price > 0:
            print(f'[CONTINUOUS] {symbol}: {base_price:.4f} ({base_pct:+.2f}%)')
            send_result({'symbol': symbol, 'price': base_price, 'pct': base_pct,
                         'prev': base_prev, 'marketState': 'REGULAR',
                         'isFutures': False, 'futuresSym': None,
                         'hasExtendedData': False, 'asOf': as_of})
            return

        def _pct(price, prev):
            if prev and prev > 0:
                return (price - prev) / prev * 100
            return 0

        def _send_futures(state_label):
            pct = _pct(fut_price, fut_prev) if fut_prev else fut_data.get('regularMarketChangePercent') or 0
            print(f"[{state_label}] {symbol} via {futures_sym}: {fut_price:.2f} ({pct:+.2f}%)")
            import time as _t
            send_result({'symbol': symbol, 'price': fut_price, 'pct': pct,
                         'prev': fut_prev, 'marketState': state_label,
                         'isFutures': True, 'futuresSym': futures_sym, 'asOf': _t.time()})

        # ── WALL-CLOCK ET TIME CHECK ─────────────────────────────────────────────
        # Yahoo's marketState can lag by several minutes at open/close transitions.
        # Use actual clock time (ET = UTC-5 standard / UTC-4 DST) as ground truth.
        from datetime import timedelta
        now_utc = datetime.now(timezone.utc)
        # Determine ET offset: DST runs second Sunday in March → first Sunday in November
        year = now_utc.year
        dst_start = datetime(year, 3,  8, 7, 0, tzinfo=timezone.utc) + timedelta(days=(6 - datetime(year, 3,  8).weekday()) % 7)
        dst_end   = datetime(year, 11, 1, 6, 0, tzinfo=timezone.utc) + timedelta(days=(6 - datetime(year, 11, 1).weekday()) % 7)
        et_offset = timedelta(hours=-4) if dst_start <= now_utc < dst_end else timedelta(hours=-5)
        now_et = now_utc + et_offset
        dow = now_et.weekday()           # 0=Mon … 4=Fri, 5=Sat, 6=Sun
        hm  = now_et.hour * 60 + now_et.minute  # minutes since midnight ET
        # HOLIDAY FIX (2026-09-07): dow alone can't tell a real trading Monday
        # apart from a market-holiday Monday (Labor Day, MLK Day, etc.) — both
        # have 0<=dow<=4. Use the real NYSE holiday calendar (see
        # _is_nyse_trading_day above, a server-side port of monitor.html's own
        # isNyseTradingDay) so the session badge stays correct on any weekday
        # holiday, not just weekends.
        is_trading_day = _is_nyse_trading_day(now_et.date())
        # NYSE regular session: trading days only, 9:30–16:00 ET
        clock_regular = is_trading_day and (570 <= hm < 960)   # 9:30=570, 16:00=960
        # NYSE pre-market: trading days only, 4:00–9:30 ET
        clock_pre     = is_trading_day and (240 <= hm < 570)
        # NYSE post-market: trading days only, 16:00–20:00 ET
        clock_post    = is_trading_day and (960 <= hm < 1200)
        # 23/5 OVERNIGHT session (9:00pm-4:00am ET, Sun-Thu nights) — see _session_clock.
        # The 8:00-9:00pm pause is intentionally NOT its own state: it stays POST.
        clock_night   = _session_clock(now_et)['night']
        # 23/5 OVERNIGHT PRICE: Yahoo's frozen postMarketPrice sits at the ~8pm print all night,
        # but its quote data carries a separate overnightMarketPrice/Time (the "Overnight" line on
        # finance.yahoo.com). Use it whenever it is a genuine overnight-session print that is newer
        # than the post-market one; everything downstream (NIGHT carry, PRE-carry, %s, asOf) then
        # works off the live overnight price with no further changes.
        _ov_price = base.get('overnightMarketPrice') or 0
        _ov_time  = base.get('overnightMarketTime') or 0
        # Yahoo's JSON APIs return null for the overnight price (see _yahoo_overnight_from_page), so during
        # the night session read it from the quote page. Plain stock/ETF tickers only, and only if the API gave nothing usable.
        if (clock_night and not (_ov_price > 0 and _ov_time and _ov_time > (post_time or 0))
                and re.fullmatch(r'[A-Za-z0-9.\-]{1,10}', symbol or '')
                and not symbol.upper().endswith('-USD') and not is_continuous):
            _pg = _yahoo_overnight_from_page(symbol)
            if _pg:
                _ov_price, _ov_time = _pg['price'], _pg['time']
        if _ov_price > 0 and _ov_time and _ov_time > (post_time or 0) and _ts_in_night_session(_ov_time, et_offset):
            print(f"[OVERNIGHT] {symbol}: using Yahoo overnight price {_ov_price:.4f} (ts={_ov_time}) over post-market {post_price:.4f} (ts={post_time})")
            post_price = _ov_price
            post_time  = _ov_time
            if re.fullmatch(r'[A-Za-z0-9.\-]{1,10}', symbol or '') and not is_continuous:
                _onh_record(symbol, _ov_time, _ov_price)   # feeds the overnight sparkline (see _onh_merge_into_chart)
            post_pct = ((post_price - base_prev) / base_prev * 100) if base_prev else 0
            post_pct_vs_close = ((post_price - base_price) / base_price * 100) if base_price else 0
        et_time_str = now_et.strftime('%a %H:%M')
        print(f'[futures-price] wall-clock ET: {et_time_str} regular={clock_regular} pre={clock_pre} post={clock_post} trading_day={is_trading_day}, Yahoo says market_state={market_state}')

        # ── REGULAR SESSION ──────────────────────────────────────────────────────
        # Trust clock over Yahoo's marketState (Yahoo can lag 1-5 min at open/close).
        # clock_post acts as a hard override: if wall clock says it's past 4 PM ET,
        # NEVER route to REGULAR even if Yahoo still says 'REGULAR' (stale lag).
        # Similarly clock_pre overrides stale REGULAR at open (shouldn't happen but safe).
        # Non-trading-day guard (weekend OR a NYSE holiday, see is_trading_day above):
        # Yahoo sometimes returns marketState='REGULAR' on a day the exchange is
        # actually closed before it refreshes — clock_regular is already False on
        # a non-trading day, but the Yahoo state alone could still slip through
        # via the `or` just below. Block it explicitly, holidays included.
        clock_non_trading = not is_trading_day
        if (market_state == 'REGULAR' or clock_regular) and not clock_post and not clock_pre and not clock_night and not clock_non_trading and base_price > 0:
            print(f'[REGULAR] {symbol}: {base_price:.2f} ({base_pct:+.2f}%) clock={clock_regular} yahoo={market_state}')
            send_result({'symbol': symbol, 'price': base_price, 'pct': base_pct,
                         'prev': base_prev, 'marketState': 'REGULAR',
                         'isFutures': False, 'futuresSym': futures_sym,
                         'hasExtendedData': False, 'asOf': as_of})
            return

        # ── POST-MARKET (4:00–8:00 PM ET weekdays) ───────────────────────────────
        if (market_state in ('POST', 'POSTPOST') and not clock_night) or clock_post:
            if fut_price > 0 and futures_sym:
                _send_futures('POST')
                return
            if post_price > 0:
                # PRIMARY pct: current LIVE price vs YESTERDAY's close — the
                # same baseline as REGULAR/PRE, just with the freshest price
                # plugged in. Confirmed against Yahoo's own After Hours quote:
                # price 96.51 vs prev close 97.33 = -0.84%, matching Yahoo's
                # headline exactly. This is NOT frozen at the 4pm print
                # (that undercounts any post-market move) and NOT measured
                # vs the 4pm close either (that answers "how far since the
                # bell", a different question — +0.44% here, not -0.84%).
                # `post_pct` already computed this a few lines up.
                # extPct is the SEPARATE secondary number — how far price has
                # moved since the close — for UI that wants to annotate the
                # live extended price the way Yahoo's own watchlist shows a
                # small overnight/post-market % under the main one, later at
                # night once it switches to its dual-row "At close" + small
                # "Overnight" display.
                ext_pct = post_pct_vs_close or _pct(post_price, base_price) or post_pct
                # BUG FIX: this used to stamp asOf with the CURRENT wall-clock
                # time (_t.time()) regardless of how old the underlying candle
                # actually was. That made a price that hadn't moved in hours
                # look perfectly live to the client's staleness check — which
                # is exactly why a frozen post-market print could sit on screen
                # looking "live" all night. Use the real candle/print timestamp
                # (post_time) when we have one; only fall back to "now" if we
                # genuinely have no timestamp at all (better than showing 0).
                import time as _t
                real_asof = post_time or _t.time()
                send_result({'symbol': symbol, 'price': post_price, 'pct': post_pct,
                             'extPct': ext_pct, 'extPrice': post_price,
                             'prev': base_prev, 'marketState': 'POST',
                             'isFutures': False, 'futuresSym': futures_sym,
                             'hasExtendedData': True, 'asOf': real_asof})
                return
            # 4:00–4:15 PM ET gap: futures maintenance, no post-market data yet
            # Show last regular-session close labeled POST so UI shows "Post-Market"
            if base_price > 0:
                print(f"[POST gap] {symbol}: maintenance window, showing close {base_price:.2f}")
                send_result({'symbol': symbol, 'price': base_price, 'pct': base_pct,
                             'prev': base_prev, 'marketState': 'POST',
                             'isFutures': False, 'futuresSym': futures_sym,
                             'hasExtendedData': False, 'asOf': as_of})
                return

        # ── PRE-MARKET (4:00–9:30 AM ET weekdays) ────────────────────────────────
        if (market_state == 'PRE' and not clock_night) or clock_pre:
            if fut_price > 0 and futures_sym:
                _send_futures('PRE')
                return
            if pre_price > 0:
                pct = pre_pct or _pct(pre_price, base_prev)
                import time as _t
                real_asof = pre_time or _t.time()
                send_result({'symbol': symbol, 'price': pre_price, 'pct': pct,
                             'prev': base_prev, 'marketState': 'PRE',
                             'isFutures': False, 'futuresSym': futures_sym,
                             'hasExtendedData': True, 'asOf': real_asof})
                return
            # BUG FIX: this used to fall straight through to the "PRE gap"
            # block below whenever pre_price was 0 — which is the NORMAL
            # case for most symbols from 4:00am right up until real
            # pre-market volume picks up (often not until ~6-7am ET). That
            # block showed base_price (=regularMarketPrice = YESTERDAY's
            # already-known close, since today's regular session hasn't
            # opened yet), silently discarding the entire evening/overnight
            # move and resetting the displayed %/badge to a misleading
            # flat "Pre-market" state hours before any real pre-market data
            # exists. Keep carrying last night's post-market/overnight close
            # (post_price — same value shown all night) and keep
            # marketState='POST' until real pre-market trades actually
            # appear (pre_price>0 above). The client badge now reads
            # marketState directly (see getSessionBadge in monitor.html)
            # instead of guessing off wall-clock alone, so this keeps the
            # UI correctly on "Post-Market" through the whole dead zone.
            if post_price > 0:
                ext_pct = post_pct_vs_close or _pct(post_price, base_price) or post_pct
                import time as _t
                real_asof = post_time or _t.time()
                # 23/5: the carried print is usually a NIGHT-session print now (e.g. 3:50am),
                # so tag it by the session it was actually struck in; POST otherwise.
                _carry_state = 'NIGHT' if _ts_in_night_session(post_time, et_offset) else 'POST'
                print(f"[PRE-carry] {symbol}: past 4am, no real pre-market print yet — "
                      f"keeping last extended close {post_price:.2f} tagged {_carry_state} (real ts={post_time})")
                send_result({'symbol': symbol, 'price': post_price, 'pct': post_pct,
                             'extPct': ext_pct, 'extPrice': post_price,
                             'prev': base_prev, 'marketState': _carry_state,
                             'isFutures': False, 'futuresSym': futures_sym,
                             'hasExtendedData': True, 'asOf': real_asof})
                return
            # BUG FIX (2026-09-07, explicit user rule): "no pre-market AND no
            # post-market/overnight data at all" means the most recent thing
            # we're showing is still yesterday's regular close — i.e. exactly
            # the "haven't gotten new data yet" case, same as the post_price
            # branch just above. This used to label it 'PRE', which reads as
            # "live/updating" — wrong on two counts: (1) nothing here is live,
            # it's the same last-close value case 2 above already correctly
            # calls POST; (2) on a holiday, Yahoo often has no post-market
            # print for a given symbol at all yet still reports market_state
            # 'PRE' all day, so this branch — not the rare "brand-new listing"
            # edge case it was originally written for — became the ACTUAL,
            # common path hit for ordinary stocks/ETFs, incorrectly badging
            # them PRE while a sibling symbol with real post-market data
            # correctly showed POST for the identical "just showing yesterday's
            # close" situation. Per explicit rule: PRE is reserved for when we
            # actually have new (live) data; POST covers every case where the
            # prior close is still all we've got, regardless of which upstream
            # field it came from.
            if base_price > 0:
                print(f"[stale-close] {symbol}: no pre-market or post-market data at all, showing last close {base_price:.2f} as POST")
                send_result({'symbol': symbol, 'price': base_price, 'pct': base_pct,
                             'prev': base_prev, 'marketState': 'POST',
                             'isFutures': False, 'futuresSym': futures_sym,
                             'hasExtendedData': False, 'asOf': as_of})
                return

        # ── CLOSED / OVERNIGHT / WEEKEND ─────────────────────────────────────────
        if fut_price > 0:
            _send_futures('CLOSED')
            return

        # ── POST-MARKET CARRY: after 8 PM ET and overnight/weekends, keep showing
        # the last post-market price with POST tag rather than reverting to the
        # regular close. Yahoo still returns postMarketPrice overnight so we use it.
        # This covers the gap from 8 PM Friday → 4 AM Monday (pre-market opens).
        if post_price > 0 and not clock_regular and not clock_pre:
            # Same convention as the regular POST branch above: `pct` is the
            # live carried price vs YESTERDAY's close (matches Yahoo's
            # headline number through the evening); `extPct` is the
            # since-4pm-close move, kept only as a secondary annotation.
            ext_pct = post_pct_vs_close or _pct(post_price, base_price) or post_pct
            # DIAGNOSTIC: is this actually a live/moving Blue Ocean overnight
            # print, or the same 8pm post-market close being carried forward
            # unchanged? post_time is Yahoo's own postMarketTime timestamp —
            # if it's within the last ~30 min, Yahoo IS updating this field
            # overnight (Blue Ocean data is flowing through postMarketPrice)
            # and a real overnight-pricing feature is just a badge/label away.
            # If it's stuck at ~8:00pm ET no matter when you check, Yahoo's
            # public quote fields aren't carrying Blue Ocean data at all and
            # a genuinely different endpoint/field would be needed instead.
            import time as _t2
            _age_min = ((_t2.time() - post_time) / 60) if post_time else None
            _fresh = 'FRESH (live overnight data!)' if (_age_min is not None and _age_min < 30) else f'STALE ({_age_min:.0f}min old — frozen post-market print, not live)' if _age_min is not None else 'UNKNOWN (no timestamp)'
            print(f"[POST-carry] {symbol}: overnight/weekend, carrying post-market price {post_price:.2f} (real ts={post_time}) — {_fresh}")
            import time as _t
            real_asof = post_time or _t.time()
            send_result({'symbol': symbol, 'price': post_price, 'pct': post_pct,
                         'extPct': ext_pct, 'extPrice': post_price,
                         'prev': base_prev, 'marketState': 'NIGHT' if clock_night else 'POST',
                         'isFutures': False, 'futuresSym': futures_sym,
                         'hasExtendedData': True, 'asOf': real_asof})
            return

        # ── LAST RESORT: stale close (better than nothing) ───────────────────────
        if base_price > 0:
            # BUG FIX (2026-09-07, explicit user rule): this branch is only ever
            # reached with zero live pre/post/futures data of any kind — the
            # PRE-MARKET and POST-MARKET branches above already return directly
            # (now always labeled POST when base_price is all they have too, see
            # the matching fix a few lines up) whenever clock_pre/clock_post is
            # true and base_price>0, so by the time execution falls through to
            # here neither of those can still be true. The old ternary's 'PRE'/
            # market_state branches were therefore unreachable in practice, but
            # even in the abstract they'd violate the same rule: nothing here is
            # live, so the badge should always read POST, never a raw Yahoo
            # state or a wall-clock guess implying a live update is imminent.
            stale_state = 'NIGHT' if clock_night else 'POST'  # 23/5: wall-clock night session wins; pause/weekend stay POST
            print(f"[STALE] {symbol}: no live data, showing last close {base_price:.2f} as {stale_state}")
            send_result({'symbol': symbol, 'price': base_price, 'pct': base_pct,
                         'prev': base_prev, 'marketState': stale_state,
                         'isFutures': False, 'futuresSym': futures_sym,
                         'hasExtendedData': False, 'asOf': as_of})
            return

        print(f"[futures-price] COMPLETE FAILURE for {symbol}")
        send_result({'symbol': symbol, 'price': 0, 'pct': 0, 'prev': 0,
                     'marketState': 'UNKNOWN', 'isFutures': False, 'futuresSym': futures_sym,
                     'asOf': 0})

    def handle_debug_price(self):
        """Raw Yahoo diagnostic — hit /debug-price?symbol=VXUS in browser."""
        import json as _json
        from urllib.parse import parse_qs, urlparse
        qs  = parse_qs(urlparse(self.path).query)
        sym = qs.get('symbol', ['VXUS'])[0].upper()

        out = {'symbol': sym, 'endpoints': {}}

        def fetch(url):
            try:
                req = urllib.request.Request(url, headers={
                    'User-Agent': 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36',
                    'Accept': 'application/json',
                    'Referer': 'https://finance.yahoo.com',
                })
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=10) as r:
                    return _json.loads(r.read()), None
            except Exception as e:
                return None, str(e)

        import datetime, time
        now_utc = datetime.datetime.now(datetime.timezone.utc)
        out['now_utc'] = now_utc.isoformat()
        out['now_ts']  = time.time()

        # ET DST
        y = now_utc.year
        dst_s = datetime.datetime(y,3,8,7,0,tzinfo=datetime.timezone.utc) + datetime.timedelta(days=(6-datetime.datetime(y,3,8).weekday())%7)
        dst_e = datetime.datetime(y,11,1,6,0,tzinfo=datetime.timezone.utc) + datetime.timedelta(days=(6-datetime.datetime(y,11,1).weekday())%7)
        et_off = datetime.timedelta(hours=-4) if dst_s <= now_utc < dst_e else datetime.timedelta(hours=-5)
        now_et = now_utc + et_off
        # Same day-rollback fix as _et_session_windows(): 12am-4am ET is still
        # last night's overnight carry, and the post window extends to the
        # next trading day's pre-market open rather than a hard 8pm cutoff.
        ref_et = now_et
        if ref_et.hour < 4:
            ref_et = ref_et - datetime.timedelta(days=1)
        if ref_et.weekday() == 5:
            ref_et = ref_et - datetime.timedelta(days=1)
        elif ref_et.weekday() == 6:
            ref_et = ref_et - datetime.timedelta(days=2)
        midnight_et = datetime.datetime(ref_et.year, ref_et.month, ref_et.day, tzinfo=datetime.timezone.utc) - et_off
        next_day = ref_et + datetime.timedelta(days=1)
        while next_day.weekday() >= 5:
            next_day = next_day + datetime.timedelta(days=1)
        next_midnight_et = datetime.datetime(next_day.year, next_day.month, next_day.day, tzinfo=datetime.timezone.utc) - et_off
        windows = {
            'pre_open':      (midnight_et + datetime.timedelta(hours=4)).timestamp(),
            'regular_open':  (midnight_et + datetime.timedelta(hours=9, minutes=30)).timestamp(),
            'regular_close': (midnight_et + datetime.timedelta(hours=16)).timestamp(),
            'post_close':    (next_midnight_et + datetime.timedelta(hours=4)).timestamp(),
            'now_et':        now_et.strftime('%H:%M ET'),
            'ref_trading_day': ref_et.strftime('%A %Y-%m-%d'),
        }
        out['windows'] = windows
        now_ts = time.time()
        out['clock_pre']  = windows['pre_open']      <= now_ts < windows['regular_open']
        out['clock_reg']  = windows['regular_open']  <= now_ts < windows['regular_close']
        out['clock_post'] = windows['regular_close'] <= now_ts < windows['post_close']

        # 23/5: raw look at Yahoo's overnight fields on the v7 quote endpoint
        _v7url = (f'https://query2.finance.yahoo.com/v7/finance/quote?symbols={sym}'
                  f'&fields=marketState,postMarketPrice,overnightMarketPrice,overnightMarketTime,overnightMarketChangePercent')
        try:
            _v7, _v7err = _yahoo_crumb_get_json(_v7url), None   # with cookie+crumb
        except Exception as _e7:
            _v7, _v7err = fetch(_v7url)                         # plain, for comparison
            if _v7err:
                _v7err = f'crumb request failed ({_e7}); plain request: {_v7err}'
        if _v7err:
            out['endpoints']['v7_quote_overnight'] = {'error': _v7err}
        else:
            _q = ((_v7 or {}).get('quoteResponse', {}).get('result') or [{}])[0]
            out['endpoints']['v7_quote_overnight'] = {k: _q.get(k) for k in (
                'marketState', 'postMarketPrice', 'overnightMarketPrice', 'overnightMarketTime', 'overnightMarketChangePercent')}
        with _onh_lock:
            _pts = sorted(_onh.get(sym.upper(), {}).values())
        out['recorded_overnight_points'] = {'count': len(_pts), 'first': _pts[0] if _pts else None, 'last': _pts[-1] if _pts else None, 'file': _ONH_FILE}
        try:
            out['endpoints']['overnight_from_page'] = _yahoo_overnight_from_page(sym, force=True) or 'nothing found on page'
        except Exception as _ep:
            out['endpoints']['overnight_from_page'] = {'error': str(_ep)}
        for label, url in [
            ('v8_1m_2d_ipp', f'https://query2.finance.yahoo.com/v8/finance/chart/{sym}?interval=1m&range=2d&includePrePost=true'),
            ('v8_2m_1d_ipp', f'https://query2.finance.yahoo.com/v8/finance/chart/{sym}?interval=2m&range=1d&includePrePost=true'),
            ('quoteSummary',  f'https://query2.finance.yahoo.com/v10/finance/quoteSummary/{sym}?modules=price'),
        ]:
            data, err = fetch(url)
            if err:
                out['endpoints'][label] = {'error': err}
                continue
            if 'quoteSummary' in label:
                p = data.get('quoteSummary',{}).get('result',[{}])[0].get('price',{})
                def rv(k):
                    v = p.get(k)
                    return v.get('raw') if isinstance(v, dict) else v
                out['endpoints'][label] = {
                    'marketState': p.get('marketState'),
                    'regularMarketPrice': rv('regularMarketPrice'),
                    'preMarketPrice': rv('preMarketPrice'),
                    'postMarketPrice': rv('postMarketPrice'),
                    'overnightMarketPrice': rv('overnightMarketPrice'),
                    'overnightMarketTime': rv('overnightMarketTime'),
                    'regularMarketPreviousClose': rv('regularMarketPreviousClose'),
                }
            else:
                res  = data.get('chart',{}).get('result',[{}])[0]
                meta = res.get('meta',{})
                ts_list = res.get('timestamp') or []
                closes  = (res.get('indicators',{}).get('quote',[{}])[0].get('close') or [])
                pairs   = [(t,c) for t,c in zip(ts_list, closes) if c is not None]
                def fmts(ts):
                    return datetime.datetime.fromtimestamp(ts, tz=datetime.timezone.utc).strftime('%m/%d %H:%M UTC')
                # find candles in each window
                pre_candles  = [(t,c) for t,c in pairs if windows['pre_open']      <= t < windows['regular_open']]
                post_candles = [(t,c) for t,c in pairs if windows['regular_close'] <= t < windows['post_close']]
                out['endpoints'][label] = {
                    'marketState': meta.get('marketState'),
                    'regularMarketPrice': meta.get('regularMarketPrice'),
                    'chartPreviousClose': meta.get('chartPreviousClose'),
                    'preMarketPrice_meta': meta.get('preMarketPrice'),
                    'postMarketPrice_meta': meta.get('postMarketPrice'),
                    'gmtoffset': meta.get('gmtoffset'),
                    'total_candles': len(pairs),
                    'first3': [{'ts': t, 'utc': fmts(t), 'close': c} for t,c in pairs[:3]],
                    'last5':  [{'ts': t, 'utc': fmts(t), 'close': c} for t,c in pairs[-5:]],
                    'pre_window_candles':  [{'ts': t, 'utc': fmts(t), 'close': c} for t,c in pre_candles[-5:]],
                    'post_window_candles': [{'ts': t, 'utc': fmts(t), 'close': c} for t,c in post_candles[-5:]],
                }

        body = _json.dumps(out, indent=2).encode()
        self.send_response(200)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Access-Control-Allow-Origin', '*')
        self.end_headers()
        self.wfile.write(body)

    def handle_yahoo(self):
        import json as _json
        qs = parse_qs(urlparse(self.path).query)
        symbol = qs.get("symbol", [""])[0]
        interval = qs.get("interval", ["1d"])[0]
        range_ = qs.get("range", ["1d"])[0]
        # Allow caller to request pre/post market data (needed for futures sparklines)
        include_pre_post = qs.get("includePrePost", ["false"])[0].lower() in ('true', '1')
        if not symbol:
            self.send_error(400, "Missing symbol")
            return

        def fetch_url(url):
            req = urllib.request.Request(url, headers={
                "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36",
                "Accept": "application/json",
                "Referer": "https://finance.yahoo.com"
            })
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=12) as resp:
                return _json.loads(resp.read())

        try:
            ipp = 'true' if include_pre_post else 'false'
            intraday_url = (
                f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
                f"?interval={interval}&range={range_}&includePrePost={ipp}"
            )
            data = fetch_url(intraday_url)
            meta = data.get("chart", {}).get("result", [{}])[0].get("meta", {})

            # Correct chartPreviousClose/regularMarketChangePercent for once-a-day-priced
            # assets (mutual funds). We do this UNCONDITIONALLY, not just when
            # regularMarketChangePercent is missing — Yahoo can return a non-null
            # regularMarketChangePercent that's still wrong, computed from the same stale
            # chartPreviousClose we can't trust (confirmed: v8 chart meta, quoteSummary, and
            # v7 quote all independently return the SAME wrong previousClose for these
            # symbols). This endpoint feeds loadPortChart's portfolio-total calculation
            # directly via rt.meta.chartPreviousClose, so a wrong value here silently wrongs
            # the total portfolio return shown in the UI, not just the per-holding number.
            try:
                # BUG FIX: range=5d often returned only 1 daily bar for sparsely-
                # charted mutual funds, leaving nothing to derive a distinct previous
                # close from (see matching fix in handle_futures_price). range=1mo
                # reliably returns enough trading days for a real comparison.
                daily_url = (
                    f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"
                    f"?interval=1d&range=1mo&includePrePost=false"
                )
                daily_data = fetch_url(daily_url)
                dresult = daily_data.get("chart", {}).get("result", [{}])[0]
                dmeta   = dresult.get("meta", {})
                d_ts     = dresult.get("timestamp") or []
                d_closes = (dresult.get("indicators", {}).get("quote", [{}])[0].get("close") or [])
                # Same dict.get() pitfall as the /futures-price copy of this logic: only
                # falls back when the key is MISSING, not when Yahoo returns it as null
                # (plausible for mutual funds, which have no real exchange/session info).
                # A null here throws inside _local_date below, gets swallowed by the
                # `except Exception: pass` around this whole block, and silently reverts
                # to Yahoo's original (wrong) chartPreviousClose for that request.
                gmtoffset = dmeta.get("gmtoffset")
                if gmtoffset is None:
                    gmtoffset = -14400
                bars = [(t, c) for t, c in zip(d_ts, d_closes) if t is not None and c is not None]

                curr_price = meta.get("regularMarketPrice") or dmeta.get("regularMarketPrice")
                derived_prev = None
                if bars and curr_price:
                    # NOTE: this file's top-level `from datetime import datetime, timezone`
                    # binds `datetime` to the CLASS, not the module — datetime.datetime would
                    # AttributeError here. Alias locally to avoid that trap.
                    from datetime import datetime as _dtY, timezone as _tzY
                    def _local_date(ts):
                        return _dtY.fromtimestamp(ts + gmtoffset, tz=_tzY.utc).date()
                    today_local = _local_date(_dtY.now(_tzY.utc).timestamp())
                    last_bar_date = _local_date(bars[-1][0])
                    # Same mutual-fund fix as the /futures-price copy: once-a-day-priced
                    # assets don't get a fresh intraday tick beyond their daily bars — the
                    # "current" price IS the last bar's close. If we don't detect that and
                    # just compare curr_price to that same bar, we always get exactly 0%.
                    _curr_is_last_bar = abs(curr_price - bars[-1][1]) < 1e-6
                    if (last_bar_date == today_local or _curr_is_last_bar):
                        if len(bars) >= 2:
                            derived_prev = bars[-2][1]
                        # else: only one bar even with the wider lookback — leave
                        # derived_prev as None (guard below) rather than fabricating
                        # a same-value 0% comparison.
                    else:
                        # Today's bar hasn't posted to the daily chart yet, but the live
                        # price is already fresh — the last bar we DO have is yesterday's
                        # close, which is exactly the baseline we want.
                        derived_prev = bars[-1][1]

                # Guard: never accept a derived prevClose identical to curr_price —
                # that's a degenerate comparison, not a real 0% move.
                if derived_prev and curr_price and abs(curr_price - derived_prev) < 1e-6:
                    print(f"[handle_yahoo] {symbol}: derived prevClose == price — "
                          f"not enough distinct daily bars, skipping override")
                    derived_prev = None

                if derived_prev and curr_price:
                    pct = (curr_price - derived_prev) / derived_prev * 100
                    data["chart"]["result"][0]["meta"]["regularMarketChangePercent"] = pct
                    data["chart"]["result"][0]["meta"]["chartPreviousClose"] = derived_prev
                    data["chart"]["result"][0]["meta"]["regularMarketPreviousClose"] = derived_prev
            except Exception as ex:
                print(f"[handle_yahoo] {symbol}: daily cross-check failed: {ex}")  # Best effort — return original data

            if include_pre_post:
                try:
                    _n_onh = _onh_merge_into_chart(data, symbol, interval)
                    if _n_onh:
                        print(f"[overnight-history] {symbol}: merged {_n_onh} recorded overnight point(s) into the {interval}/{range_} chart")
                except Exception as _eonh:
                    print(f"[overnight-history] {symbol}: merge skipped: {_eonh}")
            out = _json.dumps(data).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(out)
        except Exception as e:
            self.send_error(502, str(e))

    def handle_quote(self):
        """Fetch real-time quote data from Yahoo Finance v7 API — always includes regularMarketChangePercent."""
        qs = parse_qs(urlparse(self.path).query)
        symbols = qs.get("symbols", [""])[0]
        if not symbols:
            self.send_error(400, "Missing symbols")
            return
        url = (
            f"https://query1.finance.yahoo.com/v7/finance/quote"
            f"?symbols={symbols}&fields=regularMarketPrice,regularMarketChangePercent,"
            f"regularMarketChange,regularMarketPreviousClose,shortName,symbol"
        )
        try:
            req = urllib.request.Request(url, headers={
                "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36",
                "Accept": "application/json",
                "Referer": "https://finance.yahoo.com"
            })
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=12) as resp:
                data = resp.read()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(data)
        except Exception as e:
            self.send_error(502, str(e))

    def handle_news(self):
        """Fetch news from RSS feeds by category — all feeds fetched concurrently"""
        qs = parse_qs(urlparse(self.path).query)
        cat = qs.get("cat", ["all"])[0]

        FEEDS = {
            # ── MARKET ──────────────────────────────────────────────────────────
            "market": [
                ("https://rss.nytimes.com/services/xml/rss/nyt/Business.xml", "market"),
                ("https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=10000664", "market"),
                ("https://feeds.content.dowjones.io/public/rss/mw_marketpulse", "market"),
                ("https://feeds.bloomberg.com/markets/news.rss", "market"),
                ("https://cms.zerohedge.com/fullrss2.xml", "market"),
            ],
            # ── US NEWS ─────────────────────────────────────────────────────────
            "us": [
                ("https://rss.nytimes.com/services/xml/rss/nyt/US.xml", "us"),
                ("https://feeds.bbci.co.uk/news/world/us_and_canada/rss.xml", "us"),
                ("https://rss.nytimes.com/services/xml/rss/nyt/Politics.xml", "us"),
                ("https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=10000113", "us"),
                ("https://thehill.com/feed/", "us"),
                ("https://rss.politico.com/politics-news.xml", "us"),
            ],
            # ── WORLD NEWS ──────────────────────────────────────────────────────
            # BBC general world/rss.xml removed — it publishes US stories too.
            # Using targeted regional feeds only so "world" stays international.
            "world": [
                ("https://feeds.bbci.co.uk/news/world/middle_east/rss.xml", "world"),
                ("https://feeds.bbci.co.uk/news/world/europe/rss.xml", "world"),
                ("https://feeds.bbci.co.uk/news/world/asia/rss.xml", "world"),
                ("https://feeds.bbci.co.uk/news/world/latin_america/rss.xml", "world"),
                ("https://feeds.bbci.co.uk/news/world/africa/rss.xml", "world"),
                ("https://www.aljazeera.com/xml/rss/all.xml", "world"),
                ("https://rss.nytimes.com/services/xml/rss/nyt/World.xml", "world"),
                ("https://rss.nytimes.com/services/xml/rss/nyt/MiddleEast.xml", "world"),
            ],
            # ── SPORTS ──────────────────────────────────────────────────────────
            "sports": [],  # sports category disabled
        }
        FEEDS["all"] = FEEDS["market"] + FEEDS["us"] + FEEDS["world"] + FEEDS["sports"]

        feed_list = FEEDS.get(cat, FEEDS["all"])
        articles = []
        lock = threading.Lock()

        # Per-domain UA tuning — helps with Reuters, ESPN, WSJ bot detection
        FEED_UA = {
            "reuters.com":      "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
            "wsj.com":          "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
            "espn.com":         "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Safari/605.1.15",
            "foxsports.com":    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
            "api.foxsports.com": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
            "therage.co":       "Mozilla/5.0 (compatible; Feedfetcher-Google; +http://www.google.com/feedfetcher.html)",
            "bloomberg.com":    "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
            "washingtonpost.com": "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
            "zerohedge.com":    "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
            "cms.zerohedge.com": "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
            "aljazeera.com":    "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
            "feedburner.com":   "Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)",
        }
        DEFAULT_FEED_UA = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36"

        def get_feed_ua(url):
            for domain, ua in FEED_UA.items():
                if domain in url:
                    return ua
            return DEFAULT_FEED_UA

        def extract_link(item_text):
            """Extract article URL from RSS item."""
            # <link>URL</link> plain or CDATA wrapped
            m = re.search(r"<link>(?:<!\[CDATA\[)?(https?://[^\]<\s]+?)(?:\]\]>)?</link>", item_text, re.DOTALL)
            if m: return m.group(1).strip()
            # Atom-style <link href="URL"/> with double quotes
            m = re.search(r'<link[^>]+href="([^"]+)"', item_text)
            if m: return m.group(1).strip()
            # Atom-style <link href='URL'/> with single quotes
            m = re.search(r"<link[^>]+href='([^']+)'", item_text)
            if m: return m.group(1).strip()
            # <guid isPermaLink="true">URL</guid>
            m = re.search(r'<guid[^>]+isPermaLink="true"[^>]*>(https?://[^<]+)</guid>', item_text, re.I)
            if m: return m.group(1).strip()
            # <guid>URL</guid> where the value is a URL
            m = re.search(r"<guid[^>]*>(https?://[^<]+)</guid>", item_text)
            if m: return m.group(1).strip()
            return None

        # Feeds known to be slow (high-latency CDNs, international servers)
        SLOW_FEEDS = {"aljazeera.com"}

        def fetch_feed(feed_url, tag):
            try:
                ua = get_feed_ua(feed_url)
                feed_timeout = 12 if any(d in feed_url for d in SLOW_FEEDS) else 7
                req = urllib.request.Request(feed_url, headers={
                    "User-Agent": ua,
                    "Accept": "application/rss+xml,application/xml,text/xml,*/*",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Cache-Control": "no-cache",
                })
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=feed_timeout) as resp:
                    raw = resp.read().decode("utf-8", errors="replace")
                # Extract channel-level date as fallback for items with no date
                ch_date_m = re.search(r"<lastBuildDate>(.*?)</lastBuildDate>", raw)
                channel_date = ""
                if ch_date_m:
                    try:
                        channel_date = parsedate_to_datetime(ch_date_m.group(1).strip()).astimezone(timezone.utc).isoformat()
                    except Exception:
                        pass
                items = re.findall(r"<item>(.*?)</item>", raw, re.DOTALL)
                local = []
                for item in items[:12]:
                    title   = re.search(r"<title>(?:<!\[CDATA\[)?(.*?)(?:\]\]>)?</title>", item, re.DOTALL)
                    # pubDate is the standard RSS field — always prefer it
                    # dc:date is used by some feeds as an alternative
                    # Do NOT fall back to <updated> — it's used by non-date content in ESPN feeds
                    pubdate = (re.search(r"<pubDate>(.*?)</pubDate>", item) or
                               re.search(r"<dc:date>(.*?)</dc:date>", item))
                    desc    = re.search(r"<description>(?:<!\[CDATA\[)?(.*?)(?:\]\]>)?</description>", item, re.DOTALL)
                    link = extract_link(item)
                    if title and link:
                        t = re.sub(r"<[^>]+>", "", title.group(1) or "").strip()
                        d = ""
                        if desc:
                            # 1. Unescape HTML entities (e.g. ZeroHedge encodes HTML as &lt;div&gt;)
                            raw_d = html.unescape(desc.group(1) or "")
                            # 2. Strip all HTML tags
                            raw_d = re.sub(r"<[^>]+>", "", raw_d)
                            # 3. Collapse whitespace runs left behind by removed tags
                            raw_d = re.sub(r"\s+", " ", raw_d).strip()
                            # 4. Strip leading title repetition (e.g. ZeroHedge prepends the title
                            #    then dumps the article body — "Title Authored by X via Y ...")
                            t_norm = re.sub(r"\s+", " ", t).strip().lower()
                            d_norm = raw_d.lower()
                            if t_norm and d_norm.startswith(t_norm):
                                raw_d = raw_d[len(t_norm):].lstrip(" .,;:-")
                            # 5. Truncate at a clean word boundary and add ellipsis if cut
                            if len(raw_d) > 220:
                                cut = raw_d[:220].rsplit(" ", 1)[0].rstrip(" .,;:-")
                                d = cut + "…"
                            else:
                                d = raw_d
                        pd = pubdate.group(1).strip() if pubdate else ""
                        # Normalize to ISO 8601 so JS new Date() parses it reliably
                        if pd:
                            normalized = ""
                            # Try RFC 2822 (most RSS feeds including ESPN)
                            try:
                                normalized = parsedate_to_datetime(pd).astimezone(timezone.utc).isoformat()
                            except Exception:
                                pass
                            # Try ISO 8601 variants
                            if not normalized:
                                for fmt in ("%Y-%m-%dT%H:%M:%S%z", "%Y-%m-%dT%H:%M:%SZ",
                                            "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S",
                                            "%Y-%m-%dT%H:%M:%S.%f%z", "%Y-%m-%d"):
                                    try:
                                        dt = datetime.strptime(pd.strip(), fmt)
                                        if dt.tzinfo is None:
                                            dt = dt.replace(tzinfo=timezone.utc)
                                        normalized = dt.astimezone(timezone.utc).isoformat()
                                        break
                                    except Exception:
                                        pass
                            # Strip trailing offset and retry
                            if not normalized:
                                try:
                                    clean = re.sub(r"[+-]\d{2}:?\d{2}$", "", pd.strip()).strip()
                                    normalized = datetime.strptime(clean, "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).isoformat()
                                except Exception:
                                    pass
                            pd = normalized  # empty string if all failed
                        # For ESPN: pubDate is re-stamped to current time on every feed fetch.
                        # Discard it entirely and derive a synthetic date from the story ID.
                        # ESPN story IDs are monotonically increasing integers so this gives
                        # correct relative ordering even without a real timestamp.
                        if pd and "espn.com" in (link or ""):
                            pd = ""
                        # For non-ESPN: try /YYYYMMDD/ in URL
                        if not pd and link and "espn.com" not in link:
                            url_date = re.search(r'/(\d{4})(\d{2})(\d{2})(?:/|$|-)', link)
                            if url_date:
                                try:
                                    y,m,d_ = url_date.group(1), url_date.group(2), url_date.group(3)
                                    pd = datetime(int(y),int(m),int(d_), tzinfo=timezone.utc).isoformat()
                                except Exception:
                                    pass
                        # ESPN story ID -> synthetic date for stable ordering.
                        # IDs are monotonically increasing: ~35139 IDs/day.
                        # Anchor: id 48145145 = 2026-03-08 (calibrated from live data).
                        if not pd and link and "espn.com" in link:
                            sid_m = re.search(r'/_/id/(\d{7,9})/', link)
                            if sid_m:
                                try:
                                    from datetime import timedelta
                                    sid = int(sid_m.group(1))
                                    anchor_id = 48145145
                                    anchor_dt = datetime(2026, 3, 8, tzinfo=timezone.utc)
                                    delta_days = (sid - anchor_id) / 35139.0
                                    pd = (anchor_dt + timedelta(days=delta_days)).isoformat()
                                except Exception:
                                    pass
                        # No channel_date fallback — articles with no parseable date
                        # get pd="" which sorts them to the bottom in JS (-Infinity)
                        if t and not t.lower().startswith("bbc"):
                            # Stable date cache: once we assign a date to a URL, keep it.
                            # This prevents podcast/feature articles from always showing "just now"
                            # because ESPN re-stamps them with current time on every feed refresh.
                            cache_key = link.split('?')[0].rstrip('/')
                            with _article_date_cache_lock:
                                if cache_key in _article_date_cache:
                                    # Use the oldest known date for this article
                                    cached = _article_date_cache[cache_key]
                                    if pd and cached:
                                        pd = min(pd, cached)  # ISO strings compare lexicographically
                                    elif cached:
                                        pd = cached
                                if pd:
                                    _article_date_cache[cache_key] = pd
                                # Prune cache if it grows too large
                                if len(_article_date_cache) > 2000:
                                    keys = list(_article_date_cache.keys())
                                    for k in keys[:500]:
                                        del _article_date_cache[k]
                            # Persist RSS-derived dates to disk so they survive proxy
                            # restarts — without this ESPN re-stamps wipe the cache
                            if pd:
                                _save_date_cache()
                            local.append({"title": t, "link": link, "pubDate": pd, "description": d, "tag": tag})
                with lock:
                    articles.extend(local)
            except Exception as e:
                print(f"Feed error [{tag}] {feed_url}: {e}")

        # Fetch all feeds concurrently — all threads share a single 14s wall-clock window
        # (raised from 9s to accommodate slow feeds like Al Jazeera)
        threads = [threading.Thread(target=fetch_feed, args=(url, tag), daemon=True) for url, tag in feed_list]
        for t in threads: t.start()
        deadline = __import__('time').time() + 14
        for t in threads:
            remaining = deadline - __import__('time').time()
            if remaining > 0:
                t.join(timeout=remaining)

        # Deduplicate: first by URL (catches same story re-published with new timestamp),
        # then by title prefix (catches same story from different sources)
        seen_urls = set()
        seen_titles = set()
        unique = []
        for a in articles:
            url_key = a.get("link", "").split("?")[0].rstrip("/")  # strip query params
            title_key = a["title"][:60].lower().strip()
            if url_key and url_key in seen_urls:
                continue
            if title_key in seen_titles:
                continue
            if url_key:
                seen_urls.add(url_key)
            seen_titles.add(title_key)
            unique.append(a)

        # Drop articles older than 7 days to prevent stale RSS feeds surfacing old content
        cutoff = datetime.now(timezone.utc).timestamp() - 7 * 24 * 3600
        def within_age(a):
            pd = a.get("pubDate", "")
            if not pd:
                return True  # no date = keep
            try:
                dt = datetime.fromisoformat(pd)
                if dt.tzinfo is None:
                    dt = dt.replace(tzinfo=timezone.utc)
                return dt.timestamp() >= cutoff
            except Exception:
                return True
        unique = [a for a in unique if within_age(a)]

        # For articles still missing a pubDate, try to fetch it from the article page
        # (ESPN podcast/feature articles often omit pubDate from RSS)
        _now_ts = datetime.now(timezone.utc).timestamp()
        def _needs_real_date(a):
            if not any(h in a.get("link","") for h in ["espn.com","cnbc.com","politico.com"]):
                return False
            pd = a.get("pubDate","")
            if not pd:
                return True
            try:
                dt = datetime.fromisoformat(pd)
                if dt.tzinfo is None: dt = dt.replace(tzinfo=timezone.utc)
                age_secs = _now_ts - dt.timestamp()
                return age_secs < 300  # pubDate within 5 min = ESPN re-stamped it
            except Exception:
                return False
        dateless = [a for a in unique if _needs_real_date(a)]
        if dateless:
            def fetch_article_date(article):
                url = article.get("link","")
                cache_key = url.split("?")[0].rstrip("/")
                # Check cache first
                with _article_date_cache_lock:
                    if cache_key in _article_date_cache and _article_date_cache[cache_key]:
                        article["pubDate"] = _article_date_cache[cache_key]
                        return
                try:
                    req = urllib.request.Request(url, headers={
                        "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Safari/605.1.15",
                        "Accept": "text/html,*/*",
                    })
                    with urllib.request.urlopen(req, context=ssl_ctx, timeout=3) as r:
                        # Only read first 8KB - meta tags are always in <head>
                        head_html = r.read(8192).decode("utf-8", errors="replace")
                    # Try Open Graph / JSON-LD date (works on ESPN, CNBC, Politico)
                    pub_m = (re.search(r'article:published_time[^>]+content="([^"]+)"', head_html) or
                             re.search(r"article:published_time[^>]+content='([^']+)'", head_html) or
                             re.search(r'"datePublished"\s*:\s*"([^"]+)"', head_html) or
                             re.search(r'<time[^>]+datetime="([0-9T:+\-Z]{10,30})"', head_html))
                    if pub_m:
                        raw_date = pub_m.group(1).strip()
                        try:
                            pd = datetime.fromisoformat(raw_date.replace("Z", "+00:00")).astimezone(timezone.utc).isoformat()
                            article["pubDate"] = pd
                            with _article_date_cache_lock:
                                _article_date_cache[cache_key] = pd
                                _save_date_cache()
                            print(f"[News] Fetched date for dateless article: {pd[:19]} {url[:60]}")
                        except Exception:
                            pass
                except Exception as e:
                    pass  # silently skip - article keeps existing pubDate

            import concurrent.futures as _cf
            with _cf.ThreadPoolExecutor(max_workers=3) as ex:
                list(ex.map(fetch_article_date, dateless[:5]))  # limit to 5 per refresh to stay under client timeout

        # Sort newest first — articles with no date go to the end
        def sort_key(a):
            pd = a.get("pubDate", "")
            if not pd:
                return ""
            return pd  # ISO 8601 strings sort lexicographically = chronologically

        unique.sort(key=sort_key, reverse=True)
        self.json_response(unique[:200])

    def handle_ogp(self):
        """Fetch Open Graph metadata for link previews.

        Two things were silently killing previews for a chunk of real-world
        posts (notably x.com/twitter.com status links, which is exactly what
        was reported missing):

        1. UA/headers: the old request identified itself as
           "MonitorDashboard/1.0" with no Accept-Encoding/Language/Referer —
           a fingerprint that reads as a bot to most anti-scraping stacks and
           gets served a stripped shell page (no og:image) or an outright
           4xx/consent wall instead of the real markup. x.com/twitter.com in
           particular only server-render a tweet's OG/card tags for a known
           crawler UA (Twitterbot/…); a generic UA gets the client-side React
           shell with none of the per-tweet meta tags. Other sites behind
           bot-detection (Cloudflare etc.) care about a believable full
           header set, not just the UA string.
        2. Encoding: no Accept-Encoding was sent, but some CDNs gzip the
           response anyway — decoding raw gzip bytes as utf-8 text silently
           yields zero regex matches, which looks identical to "no og tags"
           downstream and just fails closed with an empty card.

        Fix: send a real browser header set (matching what already works for
        the image path-proxy below), special-case a Twitterbot UA for
        x.com/twitter.com, explicitly gunzip/inflate by sniffing magic bytes
        (don't trust Content-Encoding), use the wall-clock-deadline fetcher
        so a stalling host can't hang the request, and retry once on
        transient failures before giving up.
        """
        qs = parse_qs(urlparse(self.path).query)
        url = qs.get("url", [None])[0]
        if not url:
            self.send_error(400, "Missing url"); return
        host = urlparse(url).netloc.lower()
        is_twitter = host in ("x.com", "twitter.com", "www.x.com", "www.twitter.com") or host.endswith((".x.com", ".twitter.com"))

        def _do_fetch():
            if is_twitter:
                # Twitter/X only server-renders per-tweet og:image/og:title for
                # recognized crawler UAs — everyone else gets the JS app shell.
                hdrs = {
                    "User-Agent": "Twitterbot/1.0",
                    "Accept": "text/html,application/xhtml+xml,*/*;q=0.8",
                }
            else:
                hdrs = {
                    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
                    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Accept-Encoding": "gzip, deflate",
                    "Referer": "https://www.google.com/",
                    "Upgrade-Insecure-Requests": "1",
                }
            req = urllib.request.Request(url, headers=hdrs)
            ctx = ssl_ctx if url.startswith("https://") else None
            return _fetch_with_deadline(req, ctx, 7, 9)

        try:
            try:
                data, ct = _do_fetch()
            except Exception as e:
                print(f"[ogp] {url} failed ({e}) — retrying once")
                data, ct = _do_fetch()

            # Some hosts gzip/deflate the body even when we didn't explicitly
            # request it — decompress by magic-byte sniffing rather than
            # trusting Content-Encoding.
            if data[:2] == b"\x1f\x8b":
                import gzip as _gzip
                try: data = _gzip.decompress(data)
                except Exception: pass
            elif data[:2] in (b"\x78\x9c", b"\x78\x01", b"\x78\xda"):
                import zlib as _zlib
                try: data = _zlib.decompress(data)
                except Exception: pass

            raw = data[:300000].decode("utf-8", errors="replace")

            def og(prop):
                m = re.search(rf'<meta[^>]+property=["\']og:{prop}["\'][^>]+content=["\']([^"\']+)["\']', raw, re.I)
                if not m:
                    m = re.search(rf'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:{prop}["\']', raw, re.I)
                return m.group(1).strip() if m else ""
            def tw(name):
                m = re.search(rf'<meta[^>]+name=["\']twitter:{name}["\'][^>]+content=["\']([^"\']+)["\']', raw, re.I)
                if not m:
                    m = re.search(rf'<meta[^>]+content=["\']([^"\']+)["\'][^>]+name=["\']twitter:{name}["\']', raw, re.I)
                return m.group(1).strip() if m else ""
            title = og("title") or tw("title") or re.search(r"<title[^>]*>(.*?)</title>", raw, re.I|re.S)
            if hasattr(title, 'group'): title = re.sub(r"<[^>]+>","",title.group(1)).strip()
            elif not isinstance(title, str): title = ""
            image = og("image") or tw("image") or tw("image:src") or ""
            if image:
                # og:image is sometimes protocol-relative or root-relative.
                image = urljoin(url, image)
            result = {
                "title": html.unescape(title)[:120],
                "description": html.unescape(og("description") or tw("description"))[:200],
                "image": image,
                "site": html.unescape(og("site_name") or "")[:60],
                "url": url
            }
            self.json_response(result)
        except Exception as e:
            print(f"[ogp] {url} failed: {e}")
            self.json_response({"title":"","description":"","image":"","site":"","url":url,"error":str(e)})

    @staticmethod
    def _extract_preview_text(raw_html):
        """Cheap first-sentence-or-two extraction from a raw article HTML page.

        Deliberately NOT full Readability-quality extraction -- that's what
        /reader + the client-side Readability library are for, in the
        article-detail modal. This only needs a short, good-enough snippet
        for a list row, so a single-pass regex extraction is used instead of
        a heavier dependency: drop non-content blocks, prefer a real
        <article> block when present, strip remaining tags, split into
        sentences, keep the first one or two.

        Returns '' if nothing usable was found -- caller/client both treat
        that exactly like any other failed attempt (leave the row blank),
        never as an error.
        """
        html_ = raw_html
        # Drop non-content blocks outright so their text never leaks into the
        # extracted snippet (nav links, cookie-banner copy, footer boilerplate,
        # embedded scripts/styles).
        for tag in ('script', 'style', 'noscript', 'header', 'footer', 'nav', 'aside', 'form'):
            html_ = re.sub(rf'<{tag}\b[^>]*>.*?</{tag}>', ' ', html_, flags=re.I | re.S)
        # Prefer a real <article> block when the page has one -- much less
        # likely to include sidebar/related-stories text than the full <body>.
        art_m = re.search(r'<article\b[^>]*>(.*?)</article>', html_, re.I | re.S)
        body_html = art_m.group(1) if art_m else html_
        # Mark block-level boundaries as newlines BEFORE stripping tags, so a
        # byline/dateline div sitting right before the real lead paragraph
        # (e.g. <div class="byline">By Jane Doe</div><p>The Fed...</p>) can't
        # run on into it as one continuous "sentence" once tags are gone --
        # each block becomes its own line instead.
        body_html = re.sub(r'<(?:p|div|li|h[1-6]|br|article|section)\b[^>]*>', '\n', body_html, flags=re.I)
        body_html = re.sub(r'</(?:p|div|li|h[1-6]|article|section)\s*>', '\n', body_html, flags=re.I)
        # Strip all remaining (inline) tags, decode entities.
        text = re.sub(r'<[^>]+>', '', body_html)
        text = html.unescape(text)
        # Collapse horizontal whitespace within a line, but keep the line
        # breaks from the block-boundary markers above as paragraph splits.
        lines = [re.sub(r'[ \t]+', ' ', ln).strip() for ln in text.split('\n')]
        # Skip empty lines and very short fragments (byline/dateline/nav-crumb
        # noise like "By Jane Doe" or "Share this article") -- a real lead
        # paragraph is essentially never under ~25 characters.
        lines = [ln for ln in lines if len(ln) >= 25]
        if not lines:
            return ''
        lead = lines[0]
        # Split the lead paragraph into sentences on '. '/'? '/'! ' followed
        # by a capital/digit/quote-mark or end of string -- good enough for a
        # short preview snippet, not meant to be a general-purpose tokenizer.
        sentences = re.split(r'(?<=[.!?])\s+(?=[A-Z0-9"\u201C])', lead)
        sentences = [s.strip() for s in sentences if s.strip()]
        if not sentences:
            return ''
        out = sentences[0]
        if len(out) < 200 and len(sentences) > 1:
            out = out + ' ' + sentences[1]
        # Same 220-char truncation-at-a-word-boundary convention already used
        # for RSS descriptions elsewhere in this file, so a fallback preview
        # reads consistently with a real one.
        if len(out) > 220:
            cut = out[:220].rsplit(' ', 1)[0].rstrip(' .,;:-')
            out = cut + '…'
        return out

    def handle_article_preview(self):
        """Fallback preview text for a news item whose RSS <description> was
        blank -- fetches the article page itself and extracts the first
        sentence or two of real body text, so the "All News" panel isn't
        left with an empty preview line just because an outlet's own feed
        didn't include a synopsis for that particular item.
        """
        qs = parse_qs(urlparse(self.path).query)
        url = qs.get("url", [None])[0]
        if not url:
            self.send_error(400, "Missing url"); return

        now = _time.time()
        with _article_preview_cache_lock:
            cached = _article_preview_cache.get(url)
            if cached and (now - cached[0]) < _ARTICLE_PREVIEW_TTL:
                self.json_response({"preview": cached[1], "url": url, "cached": True})
                return

        def _do_fetch():
            hdrs = {
                "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "en-US,en;q=0.9",
                "Accept-Encoding": "gzip, deflate",
                "Referer": "https://www.google.com/",
                "Upgrade-Insecure-Requests": "1",
            }
            req = urllib.request.Request(url, headers=hdrs)
            ctx = ssl_ctx if url.startswith("https://") else None
            return _fetch_with_deadline(req, ctx, 6, 8)

        try:
            try:
                data, ct = _do_fetch()
            except Exception as e:
                print(f"[article-preview] {url} failed ({e}) — retrying once")
                data, ct = _do_fetch()

            # Some hosts gzip/deflate the body even when not explicitly
            # requested -- decompress by magic-byte sniffing, same as /ogp.
            if data[:2] == b"\x1f\x8b":
                import gzip as _gzip
                try: data = _gzip.decompress(data)
                except Exception: pass
            elif data[:2] in (b"\x78\x9c", b"\x78\x01", b"\x78\xda"):
                import zlib as _zlib
                try: data = _zlib.decompress(data)
                except Exception: pass

            raw = data[:600000].decode("utf-8", errors="replace")
            preview = self._extract_preview_text(raw)

            with _article_preview_cache_lock:
                _article_preview_cache[url] = (_time.time(), preview)
                if len(_article_preview_cache) > 2000:
                    for k in list(_article_preview_cache.keys())[:500]:
                        del _article_preview_cache[k]

            self.json_response({"preview": preview, "url": url})
        except Exception as e:
            print(f"[article-preview] {url} failed: {e}")
            self.json_response({"preview": "", "url": url, "error": str(e)})

    # ── Persistent cookie jar (lives for the proxy process lifetime) ─────────
    _cookie_jar = {}
    _cookie_lock = threading.Lock()

    def _store_cookies(self, host, headers):
        with self._cookie_lock:
            jar = self._cookie_jar.setdefault(host, {})
            for hdr, val in headers:
                if hdr.lower() == 'set-cookie':
                    pair = val.split(';')[0].strip()
                    if '=' in pair:
                        k, _, v = pair.partition('=')
                        jar[k.strip()] = v.strip()

    def _get_cookies(self, host):
        with self._cookie_lock:
            combined = {}
            for domain, jar in self._cookie_jar.items():
                if host == domain or host.endswith('.' + domain):
                    combined.update(jar)
            return '; '.join(f'{k}={v}' for k, v in combined.items())

    def _raw_get(self, url):
        """Single GET via http.client. Always tries HTTPS first (fixes Errno 61).
        Uses domain-specific headers to improve bot-detection pass rate."""
        parsed = urlparse(url)
        host = parsed.netloc
        path = (parsed.path or '/') + (('?' + parsed.query) if parsed.query else '')
        cookies = self._get_cookies(host)
        if any(d in host for d in ('wsj', 'barrons', 'dowjones')):
            referer = 'https://www.google.com/search?q=finance+news'
            ua = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36'
        elif 'bloomberg' in host:
            referer = 'https://www.google.com/search?q=bloomberg+markets'
            ua = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36'
        elif 'seekingalpha' in host:
            referer = 'https://www.google.com/search?q=seeking+alpha+finance'
            ua = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36'
        elif 'cnbc' in host:
            referer = 'https://www.google.com/search?q=cnbc+finance+news'
            ua = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36'
        else:
            referer = 'https://www.google.com/'
            ua = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36'
        hdrs = {
            'Host': host,
            'User-Agent': ua,
            'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8',
            'Accept-Language': 'en-US,en;q=0.9',
            'Accept-Encoding': 'gzip, deflate',
            'Referer': referer,
            'DNT': '1',
            'Upgrade-Insecure-Requests': '1',
            'Sec-Fetch-Dest': 'document',
            'Sec-Fetch-Mode': 'navigate',
            'Sec-Fetch-Site': 'cross-site',
            'Sec-Fetch-User': '?1',
            'Connection': 'close',
            'Cache-Control': 'max-age=0',
        }
        if cookies:
            hdrs['Cookie'] = cookies
        conn = None
        try:
            conn = http.client.HTTPSConnection(host, timeout=20, context=ssl_ctx)
            conn.request('GET', path, headers=hdrs)
            resp = conn.getresponse()
        except OSError:
            try:
                if conn: conn.close()
            except Exception:
                pass
            conn = http.client.HTTPConnection(host, timeout=20)
            conn.request('GET', path, headers=hdrs)
            resp = conn.getresponse()
        self._store_cookies(host, resp.getheaders())
        raw = resp.read(3 * 1024 * 1024)
        try:
            conn.close()
        except Exception:
            pass
        return resp, raw, url

    def _decode_response(self, resp, raw):
        import gzip, zlib
        enc = next((v for h, v in resp.getheaders() if h.lower() == 'content-encoding'), '')
        try:
            if 'gzip' in enc:
                raw = gzip.decompress(raw)
            elif 'deflate' in enc:
                try:
                    raw = zlib.decompress(raw)
                except zlib.error:
                    raw = zlib.decompress(raw, -zlib.MAX_WBITS)
        except Exception:
            pass
        ct = next((v for h, v in resp.getheaders() if h.lower() == 'content-type'), '')
        charset = 'utf-8'
        if 'charset=' in ct:
            charset = ct.split('charset=')[-1].strip().split(';')[0].strip() or 'utf-8'
        else:
            sniff = raw[:2048].decode('ascii', errors='replace').lower()
            m = re.search(r'charset=["\'"]?([\w-]+)', sniff)
            if m:
                charset = m.group(1)
        try:
            return raw.decode(charset, errors='replace')
        except (LookupError, UnicodeDecodeError):
            return raw.decode('utf-8', errors='replace')

    def _espn_story_html(self, url):
        """ESPN story pages return an empty HTTP 202 to non-browser clients, so the reader could never
        load them. ESPN's content API serves the same story as JSON (headline, byline, story HTML); wrap
        it in a minimal page so the normal Readability path renders it. Returns None if not an ESPN
        story or the API has nothing, so the caller falls back to the normal fetch."""
        try:
            host = (urlparse(url).netloc or '').lower()
            if not (host == 'espn.com' or host.endswith('.espn.com') or host.endswith('.espn.go.com')):
                return None
            m = re.search(r'(?:/id/|[?&]id=)([0-9]{5,12})', url)
            if not m:
                return None
            sid = m.group(1)
            for api in (f"https://content.core.api.espn.com/v1/sports/news/{sid}",
                        f"https://now.core.api.espn.com/v1/sports/news/{sid}"):
                try:
                    body, _stale = _sports_fetch('story', api, 3600,
                                                 lambda o: isinstance(o, dict) and bool(o.get('headlines')))
                    h = json.loads(body.decode('utf-8', 'replace'))['headlines'][0]
                except Exception:
                    continue
                story = h.get('story') or ''
                if not story.strip():
                    continue
                # ESPN embeds placeholders like <photo1></photo1>, <video2>, <inline1>, <alsosee> — drop them
                story = re.sub(r'</?(?:photo|video|inline|alsosee|pullquote)[0-9]*\s*/?>', '', story, flags=re.I)
                esc_ = lambda t: (str(t or '').replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;').replace('"', '&quot;'))
                img = ''
                for im in (h.get('images') or []):
                    if im.get('url') and str(im['url']).startswith('https://'):
                        img = f'<figure><img src="{esc_(im["url"])}" alt=""><figcaption>{esc_(im.get("caption"))}</figcaption></figure>'
                        break
                by = f'<p class="byline">{esc_(h.get("byline"))}</p>' if h.get('byline') else ''
                return (f'<!doctype html><html><head><meta charset="utf-8"><title>{esc_(h.get("headline"))}</title>'
                        f'<meta name="author" content="{esc_(h.get("byline"))}"></head><body><article>'
                        f'<h1>{esc_(h.get("headline"))}</h1>{by}{img}{story}</article></body></html>')
        except Exception as e:
            print(f"[reader] ESPN story API failed for {url}: {e}", flush=True)
        return None

    def handle_reader(self):
        """Fetch article HTML for Readability. HTTPS-first, cookie jar, gzip,
        redirect following. For paywalled sites, tries Google AMP cache first,
        then direct with paywall-bypass headers. Returns blocked:true for hard
        401/403 so client can show RSS description fallback."""
        from urllib.parse import quote as uq
        params = parse_qs(urlparse(self.path).query)
        url = params.get('url', [None])[0]
        if not url:
            self.send_error(400, "Missing url")
            return

        PAYWALL_DOMAINS = ('wsj.com', 'bloomberg.com', 'seekingalpha.com',
                           'ft.com', 'nytimes.com', 'theatlantic.com', 'wired.com')

        def try_amp_cache(original_url):
            """Try Google AMP cache for the URL."""
            try:
                parsed = urlparse(original_url)
                host_encoded = parsed.netloc.replace('.', '-').replace('-', '--', 0)
                path = parsed.path.lstrip('/')
                amp_url = f"https://{parsed.netloc.replace('.', '-')}.cdn.ampproject.org/v/s/{parsed.netloc}{parsed.path}"
                resp, raw, _ = self._raw_get(amp_url)
                if resp.status == 200:
                    return self._decode_response(resp, raw)
            except Exception:
                pass
            return None

        def try_with_paywall_bypass(url):
            """Try fetching with paywall-bypass tricks: Googlebot UA, referer spoofing."""
            parsed = urlparse(url)
            host = parsed.netloc
            path = (parsed.path or '/') + (('?' + parsed.query) if parsed.query else '')
            hdrs = {
                'Host': host,
                'User-Agent': 'Mozilla/5.0 (compatible; Googlebot/2.1; +http://www.google.com/bot.html)',
                'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
                'Accept-Language': 'en-US,en;q=0.9',
                'Accept-Encoding': 'gzip, deflate',
                'Referer': 'https://www.google.com/',
                'X-Forwarded-For': '66.249.66.1',  # Google IP
                'Cache-Control': 'no-cache',
                'Connection': 'close',
            }
            cookies = self._get_cookies(host)
            if cookies:
                hdrs['Cookie'] = cookies
            try:
                conn = http.client.HTTPSConnection(host, timeout=20, context=ssl_ctx)
                conn.request('GET', path, headers=hdrs)
                resp = conn.getresponse()
                self._store_cookies(host, resp.getheaders())
                raw = resp.read(3 * 1024 * 1024)
                conn.close()
                return resp, raw
            except Exception:
                return None, None

        espn_html = self._espn_story_html(url)
        if espn_html:
            self.json_response({"html": espn_html, "url": url})
            return

        try:
            is_paywall = any(d in url for d in PAYWALL_DOMAINS)
            current = url
            html = None

            # For paywall sites, try Googlebot UA first
            if is_paywall:
                resp_pb, raw_pb = try_with_paywall_bypass(url)
                if resp_pb and resp_pb.status == 200:
                    html = self._decode_response(resp_pb, raw_pb)

            # Standard fetch with redirect following
            if not html:
                for _ in range(10):
                    resp, raw, current = self._raw_get(current)
                    if resp.status in (301, 302, 303, 307, 308):
                        loc = next((v for h, v in resp.getheaders() if h.lower() == 'location'), '')
                        if not loc:
                            break
                        current = urljoin(current, loc)
                        continue
                    break

                if resp.status in (401, 403, 202):
                    # 202 = an empty "Accepted" bot-challenge page (ESPN does this) — same as blocked.
                    # Tell client it's blocked — client will show RSS description fallback
                    self.json_response({"blocked": True, "html": "", "url": current})
                    return
                if resp.status not in (200, 203):
                    raise ValueError(f"HTTP {resp.status}: {resp.reason}")
                html = self._decode_response(resp, raw)

            self.json_response({"html": html, "url": current})
        except Exception as e:
            self.json_response({"error": str(e), "html": "", "url": url})

    # ── NWS (National Weather Service) augmentation ──────────────────────
    #
    # Reported: temperature/wind/humidity all noticeably diverging from
    # Apple Weather for the same US location — confirmed NOT a coding bug
    # (renderWxModal/wxCurrentObs pass Open-Meteo's fields through with no
    # double conversion, no stale merge — the divergence is a genuine
    # forecast-MODEL difference between Open-Meteo's default US blend and
    # Apple's WeatherKit, which leans on NWS data for US points). Per
    # explicit direction: temperature/wind/humidity/precipitation are now
    # overridden with real NWS data (api.weather.gov, free, no key, US-only)
    # for locations NWS covers, since that's the same source family behind
    # most US weather apps. NWS has NO air-quality or UV-index data at all
    # (AQI is EPA/AirNow's domain; UV isn't part of NWS's forecast product)
    # — those two fields intentionally stay Open-Meteo-sourced regardless.
    #
    # Every step below is independently wrapped so ANY failure (non-US
    # location, timeout, a station reporting nothing usable, an unexpected
    # response shape) leaves the Open-Meteo baseline for that field
    # completely untouched — this is a pure enhancement layer that can
    # never take the widget down or blank out data Open-Meteo already
    # supplied.
    NWS_HEADERS = {"User-Agent": "personal-dashboard contact@example.com", "Accept": "application/geo+json"}
    # Per-call timeout for the individual api.weather.gov requests below
    # (shorter than _fetch_json's generic 15s default used elsewhere in
    # this file), plus a total wall-clock budget for the whole augmentation
    # pass (points lookup + current-obs + hourly + daily combined) — see
    # the ROOT CAUSE note above this class for why an unbounded chain of
    # otherwise well-intentioned per-step timeouts could still add up to
    # far more latency than a client is willing to wait on, even though
    # every individual step was "only" 15s and every step already degrades
    # gracefully on outright failure. _nws_points' own successful lookup is
    # 7-day cached, so in practice this budget is only fully exercised on a
    # cold cache for a given location.
    _NWS_CALL_TIMEOUT = 5
    _NWS_TOTAL_BUDGET = 8.0
    _NWS_COMPASS = {
        'N': 0, 'NNE': 22.5, 'NE': 45, 'ENE': 67.5, 'E': 90, 'ESE': 112.5, 'SE': 135, 'SSE': 157.5,
        'S': 180, 'SSW': 202.5, 'SW': 225, 'WSW': 247.5, 'W': 270, 'WNW': 292.5, 'NW': 315, 'NNW': 337.5,
    }

    def _nws_points(self, lat, lon):
        """Resolve (lat,lon) -> NWS forecast/forecastHourly/observationStations
        URLs, cached long-term (grid assignment is effectively permanent for
        a fixed point). Returns None for out-of-US-coverage points or any
        transient failure — caller treats that as "skip NWS entirely"."""
        key = (round(lat, 3), round(lon, 3))
        cached = _NWS_POINTS_CACHE.get(key)
        if cached and (_time.time() - cached[0]) < _NWS_POINTS_TTL:
            return cached[1]
        try:
            data = self._fetch_json(f"https://api.weather.gov/points/{lat:.4f},{lon:.4f}", headers=self.NWS_HEADERS, timeout=self._NWS_CALL_TIMEOUT)
            props = data.get('properties') or {}
            result = {
                'forecast': props.get('forecast'),
                'forecastHourly': props.get('forecastHourly'),
                'observationStations': props.get('observationStations'),
            }
            if not (result['forecast'] and result['forecastHourly'] and result['observationStations']):
                result = None
        except urllib.error.HTTPError:
            # 404 = genuinely outside NWS/US coverage — cache the negative
            # result too, so a non-US location doesn't re-hit this every request.
            result = None
        except Exception as e:
            print(f"[nws] points lookup failed for {lat},{lon}: {e}")
            return None  # transient failure — don't cache, just retry next time
        _NWS_POINTS_CACHE[key] = (_time.time(), result)
        return result

    def _nws_current_obs(self, points):
        """Nearest real station's latest observation: temp/humidity/wind.
        Returns None if the station has no usable fresh reading at all."""
        try:
            stations = self._fetch_json(points['observationStations'], headers=self.NWS_HEADERS, timeout=self._NWS_CALL_TIMEOUT)
            feats = stations.get('features') or []
            if not feats:
                return None
            station_id = feats[0]['properties']['stationIdentifier']
            obs = self._fetch_json(f"https://api.weather.gov/stations/{station_id}/observations/latest", headers=self.NWS_HEADERS, timeout=self._NWS_CALL_TIMEOUT)
            p = obs.get('properties') or {}

            def val(field):
                v = (p.get(field) or {}).get('value')
                return v if isinstance(v, (int, float)) else None

            temp_c = val('temperature')
            rh = val('relativeHumidity')
            wind_kmh = val('windSpeed')
            wind_dir = val('windDirection')
            if temp_c is None and rh is None and wind_kmh is None:
                return None  # station reporting nothing usable — treat as a failed attempt
            return {
                'temperature_2m': round(temp_c * 9 / 5 + 32, 1) if temp_c is not None else None,
                'relative_humidity_2m': round(rh) if rh is not None else None,
                'wind_speed_10m': round(wind_kmh * 0.621371, 1) if wind_kmh is not None else None,
                'wind_direction_10m': wind_dir,
            }
        except Exception as e:
            print(f"[nws] current-obs failed: {e}")
            return None

    def _nws_apply_current(self, current, obs):
        """Overwrites only the fields NWS actually returned a value for.
        Returns True iff temperature was overwritten — the caller uses this
        to decide whether Open-Meteo's minutely_15 blend (which otherwise
        silently out-prioritizes this in wxCurrentObs()) needs dropping."""
        temp_overwritten = False
        for field in ('temperature_2m', 'relative_humidity_2m', 'wind_speed_10m', 'wind_direction_10m'):
            v = obs.get(field)
            if v is not None:
                current[field] = v
                if field == 'temperature_2m':
                    temp_overwritten = True
        return temp_overwritten

    def _nws_hourly(self, points):
        """Returns a list of (utc_epoch_seconds, tempF, windMph, windDirDeg,
        popPercent) tuples from NWS's hourly forecast, or None on failure."""
        try:
            url = points['forecastHourly']
            url += ('&' if '?' in url else '?') + 'units=us'
            data = self._fetch_json(url, headers=self.NWS_HEADERS, timeout=self._NWS_CALL_TIMEOUT)
            periods = (data.get('properties') or {}).get('periods') or []
            out = []
            for per in periods:
                start = per.get('startTime')
                if not start:
                    continue
                try:
                    epoch = datetime.fromisoformat(start).timestamp()
                except Exception:
                    continue
                temp = per.get('temperature')
                if temp is not None and per.get('temperatureUnit') == 'C':
                    temp = temp * 9 / 5 + 32
                wind_mph = None
                nums = [int(n) for n in re.findall(r'\d+', per.get('windSpeed') or '')]
                if nums:
                    wind_mph = max(nums)  # a gusty range like "5 to 10 mph" reports the higher bound
                wind_dir = self._NWS_COMPASS.get((per.get('windDirection') or '').upper())
                pop = (per.get('probabilityOfPrecipitation') or {}).get('value')
                out.append((epoch, temp, wind_mph, wind_dir, pop))
            return out or None
        except Exception as e:
            print(f"[nws] hourly fetch failed: {e}")
            return None

    def _nws_apply_hourly(self, om_hourly, nws_hourly, tz_name):
        """Overlays NWS's per-hour temp/wind/precip-probability onto
        Open-Meteo's own hourly arrays, matched by nearest timestamp within
        a 40-minute tolerance (NWS periods land on the hour and should
        align almost exactly with Open-Meteo's own hourly grid). An index
        with no close-enough NWS point keeps Open-Meteo's original value —
        e.g. NWS's hourly horizon is shorter than Open-Meteo's 7-day one."""
        if not nws_hourly or not om_hourly.get('time'):
            return
        try:
            tz = ZoneInfo(tz_name) if tz_name and tz_name != 'auto' else None
        except Exception:
            tz = None
        if tz is None:
            return  # can't safely align timestamps without a real IANA tz name
        TOL = 40 * 60
        for i, t_str in enumerate(om_hourly['time']):
            try:
                epoch = datetime.fromisoformat(t_str).replace(tzinfo=tz).timestamp()
            except Exception:
                continue
            best, best_diff = None, None
            for cand in nws_hourly:
                diff = abs(cand[0] - epoch)
                if diff <= TOL and (best_diff is None or diff < best_diff):
                    best, best_diff = cand, diff
            if best is None:
                continue
            _, temp, wind_mph, wind_dir, pop = best
            if temp is not None:
                om_hourly['temperature_2m'][i] = temp
            if wind_mph is not None and 'wind_speed_10m' in om_hourly:
                om_hourly['wind_speed_10m'][i] = wind_mph
            if wind_dir is not None and 'wind_direction_10m' in om_hourly:
                om_hourly['wind_direction_10m'][i] = wind_dir
            if pop is not None and 'precipitation_probability' in om_hourly:
                om_hourly['precipitation_probability'][i] = pop

    def _nws_daily(self, points):
        """Returns (highs_by_date, lows_by_date) dicts keyed by 'YYYY-MM-DD'
        local calendar date, or (None, None) on failure. NWS's startTime
        already carries the correct local UTC offset, so the date portion
        (before 'T') IS the correct local calendar date — no timezone math
        needed here."""
        try:
            url = points['forecast']
            url += ('&' if '?' in url else '?') + 'units=us'
            data = self._fetch_json(url, headers=self.NWS_HEADERS, timeout=self._NWS_CALL_TIMEOUT)
            periods = (data.get('properties') or {}).get('periods') or []
            highs, lows = {}, {}
            for per in periods:
                start = per.get('startTime') or ''
                date = start[:10]
                temp = per.get('temperature')
                if not date or temp is None:
                    continue
                if per.get('temperatureUnit') == 'C':
                    temp = temp * 9 / 5 + 32
                if per.get('isDaytime'):
                    highs[date] = temp
                else:
                    lows[date] = temp
            if not highs and not lows:
                return None, None
            return highs, lows
        except Exception as e:
            print(f"[nws] daily fetch failed: {e}")
            return None, None

    def _nws_apply_daily(self, om_daily, highs, lows):
        dates = om_daily.get('time') or []
        maxes = om_daily.get('temperature_2m_max')
        mins = om_daily.get('temperature_2m_min')
        for i, date in enumerate(dates):
            if maxes is not None and highs and date in highs:
                maxes[i] = highs[date]
            if mins is not None and lows and date in lows:
                mins[i] = lows[date]

    def handle_weather(self):
        """Fetch weather from Open-Meteo (free, no API key) using ZIP or lat/lon."""
        params = parse_qs(urlparse(self.path).query)
        zip_code = params.get('zip', [None])[0]
        lat_p = params.get('lat', [None])[0]
        lon_p = params.get('lon', [None])[0]
        try:
            if zip_code and not (lat_p and lon_p):
                from urllib.parse import quote as uq
                geo_url = f"https://geocoding-api.open-meteo.com/v1/search?name={uq(zip_code)}&count=3&language=en&format=json"
                req = urllib.request.Request(geo_url, headers={"User-Agent":"Mozilla/5.0"})
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=6) as r:
                    geo = json.loads(r.read())
                results = geo.get('results', [])
                match = next((x for x in results if str((x.get('postcodes') or [None])[0]) == str(zip_code)), results[0] if results else None)
                if not match:
                    raise ValueError(f"ZIP code {zip_code} not found")
                lat = match['latitude']
                lon = match['longitude']
                location_name = f"{match.get('name','')}, {match.get('admin1','')}"
                timezone = match.get('timezone', 'auto')
            elif lat_p and lon_p:
                lat, lon = float(lat_p), float(lon_p)
                location_name = params.get('name', ['Unknown'])[0]
                timezone = params.get('tz', ['auto'])[0]
            else:
                raise ValueError("Provide zip or lat+lon")
            from urllib.parse import quote as uq
            wx_url = (
                f"https://api.open-meteo.com/v1/forecast"
                f"?latitude={lat}&longitude={lon}"
                f"&current=temperature_2m,relative_humidity_2m,apparent_temperature,weather_code,"
                f"wind_speed_10m,wind_direction_10m,precipitation,uv_index,cloud_cover"
                f"&minutely_15=temperature_2m,apparent_temperature,weather_code,precipitation"
                f"&hourly=temperature_2m,apparent_temperature,weather_code,precipitation_probability,"
                f"precipitation,wind_speed_10m,wind_direction_10m"
                f"&daily=weather_code,temperature_2m_max,temperature_2m_min,precipitation_sum,"
                f"precipitation_probability_max,uv_index_max,wind_speed_10m_max,sunrise,sunset"
                f"&temperature_unit=fahrenheit&wind_speed_unit=mph&precipitation_unit=inch"
                f"&forecast_days=7&timezone={uq(str(timezone))}"
            )
            aq_url = (
                f"https://air-quality-api.open-meteo.com/v1/air-quality"
                f"?latitude={lat}&longitude={lon}"
                f"&current=us_aqi,pm2_5,pm10,carbon_monoxide,nitrogen_dioxide,ozone"
                f"&timezone={uq(str(timezone))}"
            )
            req2 = urllib.request.Request(wx_url, headers={"User-Agent":"Mozilla/5.0"})
            req3 = urllib.request.Request(aq_url, headers={"User-Agent":"Mozilla/5.0"})
            with urllib.request.urlopen(req2, context=ssl_ctx, timeout=8) as r:
                wx = json.loads(r.read())
            try:
                with urllib.request.urlopen(req3, context=ssl_ctx, timeout=6) as r:
                    wx['air_quality'] = json.loads(r.read())
            except Exception:
                wx['air_quality'] = None
            wx['location'] = location_name
            wx['lat'] = lat
            wx['lon'] = lon

            # ── NWS augmentation (temp/wind/humidity/precip only — see the
            # helper methods above for full rationale). Never allowed to
            # affect the response if anything about it fails.
            nws_start = _time.time()
            try:
                pts = self._nws_points(lat, lon)
            except Exception as e:
                print(f"[nws] augmentation skipped: {e}")
                pts = None
            if pts:
                nws_deadline = nws_start + self._NWS_TOTAL_BUDGET
                try:
                    cur_obs = self._nws_current_obs(pts)
                    if cur_obs and wx.get('current') is not None:
                        if self._nws_apply_current(wx['current'], cur_obs):
                            wx.pop('minutely_15', None)
                except Exception as e:
                    print(f"[nws] current-obs step failed: {e}")
                if _time.time() < nws_deadline:
                    try:
                        hourly_list = self._nws_hourly(pts)
                        if hourly_list and wx.get('hourly'):
                            self._nws_apply_hourly(wx['hourly'], hourly_list, wx.get('timezone'))
                    except Exception as e:
                        print(f"[nws] hourly step failed: {e}")
                else:
                    print(f"[nws] hourly step skipped: over {self._NWS_TOTAL_BUDGET}s augmentation budget")
                if _time.time() < nws_deadline:
                    try:
                        highs, lows = self._nws_daily(pts)
                        if wx.get('daily'):
                            self._nws_apply_daily(wx['daily'], highs, lows)
                    except Exception as e:
                        print(f"[nws] daily step failed: {e}")
                else:
                    print(f"[nws] daily step skipped: over {self._NWS_TOTAL_BUDGET}s augmentation budget")
                wx['nws_augmented'] = True
            else:
                wx['nws_augmented'] = False

            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps(wx).encode())
        except Exception as e:
            self.send_response(500)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": str(e)}).encode())

    def handle_mempool_mini(self):
        """Header mempool widget feed: newest mined blocks + projected next
        block, from one short-cached upstream pair. See _mempool_mini_data."""
        data, stale = _mempool_mini_data()
        if data is None:
            self.send_response(502)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": "mempool.space unavailable", "blocks": []}).encode())
            return
        body = dict(data)
        body["stale"] = bool(stale)
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(json.dumps(body).encode())

    def handle_georelays(self):
        """Serves bitchat's own real relay-location dataset (host,lat,lon) as
        JSON, parsed server-side (via the module-level _parse_georelays_csv)
        so the client only needs to run the small, testable distance/sort
        math, not a CSV parser. Cached in-process for 6h; on a live fetch
        failure, falls back to a stale cache if one exists rather than
        failing the whole geo-chat relay-matching feature outright."""
        entries = _georelays_cache_get()
        if entries is None:
            try:
                req = urllib.request.Request(_GEORELAYS_SOURCE_URL, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=10) as r:
                    csv_text = r.read().decode('utf-8', errors='replace')
                fetched = _parse_georelays_csv(csv_text)
                if fetched:
                    _georelays_cache_set(fetched)
                    entries = fetched
            except Exception as e:
                print(f"[georelays] fetch failed: {e}")
        if entries is None:
            entries = _georelays_cache_get_stale()
        if entries is None:
            self.send_response(502)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": "georelays fetch failed", "entries": []}).encode())
            return
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cache-Control", "public, max-age=3600")
        self.end_headers()
        self.wfile.write(json.dumps({"entries": entries}).encode())


    def handle_geocode_search(self):
        """Free-text place-name search (Open-Meteo geocoding — free, no key),
        returning up to `count` candidates. Added for the Nostr geohash
        chat's location search (v2.9.75): unlike handle_weather's ZIP lookup
        above, which expects exactly one confident match, this returns a
        browsable list so the user can pick the right one (e.g. "Paris"
        matching several countries) before jumping to a geohash channel
        there. Same upstream API and request shape as handle_weather's own
        geocoding call, just returning the raw candidate list instead of
        picking one and feeding it into a weather fetch."""
        params = parse_qs(urlparse(self.path).query)
        q = (params.get('q', [''])[0] or '').strip()
        try:
            count = max(1, min(10, int(params.get('count', ['5'])[0])))
        except (TypeError, ValueError):
            count = 5
        if not q:
            self.send_response(400)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": "Provide q"}).encode())
            return
        try:
            from urllib.parse import quote as uq
            geo_url = f"https://geocoding-api.open-meteo.com/v1/search?name={uq(q)}&count={count}&language=en&format=json"
            req = urllib.request.Request(geo_url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=6) as r:
                geo = json.loads(r.read())
            results = []
            for x in (geo.get('results') or []):
                lat = x.get('latitude')
                lon = x.get('longitude')
                if lat is None or lon is None:
                    continue
                results.append({
                    "name": x.get('name', ''),
                    "admin1": x.get('admin1', ''),
                    "country": x.get('country', ''),
                    "lat": lat,
                    "lon": lon,
                })
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"results": results}).encode())
        except Exception as e:
            self.send_response(500)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": str(e)}).encode())


    # ── Live radar (NOAA MRMS composite reflectivity — free, no API key) ──
    #
    # NOAA's public time-enabled radar mosaic keeps a rolling ~4-hour window
    # of frames, refreshed roughly every 10 minutes. That's the largest
    # window any free/no-key radar source reliably provides — RainViewer's
    # free tier was restricted to a ~2h past-only window at low zoom as of
    # Jan 2026, and going further back (e.g. a true 12h loop) would require
    # either a paid archive or our own long-running snapshot cache, which
    # isn't worth the complexity here. Two mirror hosts are tried in order
    # in case one is down. US coverage only (CONUS/AK/HI/PR/Guam).
    _RADAR_BASES = [
        "https://mapservices.weather.noaa.gov/eventdriven/rest/services/radar/radar_base_reflectivity_time/ImageServer",
        "https://idpgis.ncep.noaa.gov/arcgis/rest/services/radar/radar_base_reflectivity_time/ImageServer",
    ]
    _RADAR_HEADERS = {"User-Agent": "personal-dashboard contact@example.com", "Accept": "*/*"}

    def _radar_time_extent(self):
        """Return (start_ms, end_ms) for the live mosaic's current moving
        window, trying each mirror. Cached ~3 minutes since it barely moves
        between successive polls."""
        now = _time.time()
        cached = _RADAR_META_CACHE.get('extent')
        if cached and (now - cached[0]) < 180:
            return cached[1]
        last_err = None
        for base in self._RADAR_BASES:
            try:
                info = self._fetch_json(f"{base}?f=json", headers=self._RADAR_HEADERS)
                ext = (info.get("timeInfo") or {}).get("timeExtent")
                if ext and len(ext) == 2:
                    result = (int(ext[0]), int(ext[1]))
                    _RADAR_META_CACHE['extent'] = (now, result)
                    return result
                print(f"[radar] {base}: response had no usable timeExtent")
            except Exception as e:
                print(f"[radar] time-extent fetch failed for {base}: {e}", flush=True)
                last_err = e
                continue
        print(f"[radar] time extent unavailable from any mirror — last error: {last_err}", flush=True)
        raise last_err or RuntimeError("no radar time extent available from any mirror")

    @staticmethod
    def _radar_bbox(lat, lon, w, h, half_miles=140.0):
        """Lat/lon bbox centered on (lat, lon), sized so the physical
        ground distance matches the requested image aspect ratio (no
        north-south/east-west stretch)."""
        import math
        aspect = w / float(h)
        lat_half = half_miles / 69.0
        lon_half = (half_miles * aspect) / (69.0 * max(math.cos(math.radians(lat)), 0.15))
        return (lon - lon_half, lat - lat_half, lon + lon_half, lat + lat_half)

    def handle_radar_meta(self):
        """Return the list of available frame timestamps (~15 min apart)
        across the live mosaic's reliable window (up to ~4h)."""
        params = parse_qs(urlparse(self.path).query)
        try:
            lat = float(params.get('lat', [None])[0])
            lon = float(params.get('lon', [None])[0])
        except (TypeError, ValueError):
            self.send_response(400)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": "lat and lon are required"}).encode())
            return
        try:
            start_ms, end_ms = self._radar_time_extent()
            step_ms = 15 * 60 * 1000
            # NOAA's advertised time extent runs slightly ahead of when the
            # mosaic tiles for that exact timestamp are actually finished
            # compositing. Requesting a time right at (or within a few
            # minutes of) the advertised "latest" often returns a valid,
            # error-free, but EMPTY image — no reflectivity data anywhere in
            # the bbox — because that slice hasn't finished building yet.
            # This surfaces as the newest frame(s) in the loop rendering as
            # a blank basemap with nothing over it, right after a frame just
            # 15 min older shows real storm data — a data-availability lag,
            # not a fetch failure, so it never raises and never hits the
            # except branch below. Cap how recent a frame we'll ever offer
            # by a fixed buffer so we don't serve timestamps NOAA hasn't
            # actually finished compositing yet.
            # v2.9.47: bumped 10min -> 20min. Reported symptom: the header
            # mini-preview (which always requests exactly this array's last
            # entry, with no animation to visually mask a single bad frame)
            # intermittently showed a plain basemap with no storm cells at
            # all, while the SAME modal, opened moments later and scrubbed
            # back one frame, showed real data 15 min older — i.e. this
            # exact lag, not a fetch failure or a preview-specific bug.
            # Confirmed directly from a reported case: the blank frame was
            # only ~13 minutes old at the moment it was viewed — already
            # past the old 10-minute buffer, meaning actual MRMS compositing
            # lag exceeded 10 minutes that time. 20 min is still just an
            # estimate, not a guarantee (real-world compositing lag isn't
            # observable from the client side, and can presumably run even
            # longer under heavier data volume, e.g. active severe weather)
            # — if blank latest-frames are still seen, this is still the
            # first value to increase further.
            RADAR_LAG_BUFFER_MS = 20 * 60 * 1000
            now_ms = int(_time.time() * 1000)
            capped_end_ms = min(end_ms, now_ms - RADAR_LAG_BUFFER_MS)
            # Don't let the cap collapse the window to nothing if the
            # advertised extent is already narrower than the buffer (e.g.
            # right after NOAA's own service restarts) — fall back to the
            # uncapped end rather than return zero frames.
            if capped_end_ms < start_ms:
                capped_end_ms = end_ms
            frames = []
            t = capped_end_ms
            while t >= start_ms and len(frames) < 17:
                frames.append(t)
                t -= step_ms
            frames.reverse()

            self.json_response({
                "frames": frames,
                "lat": lat,
                "lon": lon,
                "half_miles": 140,
                "source": "NOAA MRMS composite reflectivity",
                "coverage": "US only (CONUS/AK/HI/PR/Guam)",
            })
        except Exception as e:
            print(f"[radar] /radar-meta failed for lat={lat} lon={lon}: {e}", flush=True)
            self.send_response(502)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": f"radar metadata unavailable: {e}"}).encode())

    def handle_radar_frame(self):
        """Proxy a single radar reflectivity PNG frame for a given
        location/time. Frames are cached (reusing the mempool disk cache
        helpers) since a past frame never changes — only the newest one is
        ever re-requested against a moving timestamp."""
        params = parse_qs(urlparse(self.path).query)
        try:
            lat = float(params.get('lat', [None])[0])
            lon = float(params.get('lon', [None])[0])
            t_ms = int(params.get('t', [None])[0])
        except (TypeError, ValueError):
            self.send_error(400, "lat, lon and t are required")
            return
        try:
            w = max(60, min(int(params.get('w', ['300'])[0] or 300), 900))
            h = max(60, min(int(params.get('h', ['220'])[0] or 220), 700))
        except ValueError:
            w, h = 300, 220

        cache_key = f"radar-frame:{round(lat,2)}:{round(lon,2)}:{t_ms}:{w}x{h}"
        cached = _mempool_cache_get(cache_key, ttl=900)
        if cached:
            data, ct, _src = cached
            self.send_response(200)
            self.send_header("Content-Type", ct or "image/png")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Cache-Control", "public, max-age=300")
            self.end_headers()
            self.wfile.write(data)
            return

        bbox = self._radar_bbox(lat, lon, w, h)
        last_err = None
        for base in self._RADAR_BASES:
            try:
                url = (f"{base}/exportImage?bbox={bbox[0]},{bbox[1]},{bbox[2]},{bbox[3]}"
                       f"&bboxSR=4326&imageSR=4326&size={w},{h}&format=png&transparent=true"
                       f"&time={t_ms}&f=image")
                req = urllib.request.Request(url, headers=self._RADAR_HEADERS)
                data, ct = _fetch_with_deadline(req, ssl_ctx, 6, 9)
                if not data or len(data) < 100:
                    raise ValueError("empty radar image response")
                _mempool_cache_set(cache_key, data, ct or "image/png", "noaa-mrms")
                self.send_response(200)
                self.send_header("Content-Type", ct or "image/png")
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Cache-Control", "public, max-age=300")
                self.end_headers()
                self.wfile.write(data)
                return
            except Exception as e:
                print(f"[radar] frame fetch failed for {base} (lat={lat} lon={lon} t={t_ms}): {e}", flush=True)
                last_err = e
                continue
        print(f"[radar] frame unavailable from any mirror for lat={lat} lon={lon} t={t_ms}: {last_err}", flush=True)
        self.send_response(502)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(json.dumps({"error": f"radar frame unavailable: {last_err}"}).encode())

    # ── Radar basemap (CARTO Dark Matter — free, no API key) ──
    #
    # Gives the radar loop visual context (state/country borders, coastline,
    # water, roads) instead of storm cells floating on a flat background.
    # Reuses _radar_bbox with the SAME lat/lon/w/h a caller passes to
    # /radar-frame so the two images cover the same ground extent. Unlike
    # radar frames, a basemap for a given location doesn't change, so it's
    # cached far longer (24h).
    #
    # v2.9.43 — switched off Esri (Canvas/World_Dark_Gray_Base + _Reference,
    # World_Street_Map) after actually reading Esri's own live service
    # descriptions rather than assuming: World_Dark_Gray_Reference's
    # description says, verbatim, "This layer provides labels for selected
    # cities and towns ... in support of the World Dark Gray Base map" — it
    # is ONLY a labels layer, not boundaries/coastline/roads, so every prior
    # version compositing it over Base (v2.9.17 - v2.9.42) could only ever
    # add unwanted text, never the state/coastline lines that were actually
    # the point — explaining exactly the two symptoms reported (light/
    # unlined main map, labeled-but-still-unlined mini map). Esri has no
    # separate "boundaries + water, no labels" service to pair with Base
    # instead — their boundary reference layers bundle labels in with the
    # lines. CARTO's Dark Matter basemap is built specifically to split into
    # a "dark_all" (labeled) / "dark_nolabels" (identical cartography, label
    # layer switched off) pair, which is exactly what's needed for a
    # labeled main map + unlabeled-but-still-lined mini preview, so this
    # replaces the Esri approach rather than continuing to extend something
    # that structurally can't do it. Free, standard OSM+CARTO attribution
    # (see the credit line next to the modal's radar section) — CARTO's
    # anonymous no-key tier now requires a free API key as of their recent
    # policy change (confirmed via CARTO's own current FAQ,
    # docs.carto.com/faqs/carto-basemaps): requests without one still
    # return a normal, correctly-typed PNG — no fetch error, nothing this
    # code could detect on its own — but the tile is stamped with a
    # repeated "API key required" watermark in place of usable cartography,
    # which is exactly what "map lines/ocean lines are gone" looks like.
    # Get a free key (no CARTO account needed, ~1 minute) at
    # https://carto.com/basemaps/apikey and set CARTO_API_KEY — see
    # _CARTO_API_KEY below.
    #
    # CARTO serves this as 256px Web Mercator XYZ tiles, not a single
    # bbox->image export, so _build_basemap_image() fetches every tile
    # touching _radar_bbox()'s lat/lon box at a zoom level chosen to roughly
    # match the requested pixel width, stitches them with Pillow, and crops
    # to the exact bbox before resizing to w x h. Web Mercator's vertical
    # scale differs slightly from the plain equirectangular bbox the NOAA
    # radar frame itself is rendered in (bboxSR=4326, no reprojection), but
    # over the ~280-mile-wide window this app uses (_radar_bbox's default
    # half_miles=140) that difference is a small fraction of one percent —
    # not visible layered under a semi-transparent radar overlay. Requires
    # Pillow (`pip install Pillow`), same dependency the old approach added.
    #
    # Two styles, selected by ?style=:
    #   (default)  dark_all      — labels included (city/state names),
    #              used by the modal's larger Live Radar view where labels
    #              are legible and wanted.
    #   plain      dark_nolabels — the SAME borders/coastline/water/roads,
    #              label layer off, used by the small header mini-preview
    #              where text is illegible at 40x30px and was just noise.
    _CARTO_TILE_URL = "https://{s}.basemaps.cartocdn.com/{style}/{z}/{x}/{y}.png"
    _CARTO_SUBDOMAINS = ["a", "b", "c", "d"]
    _CARTO_HEADERS = {"User-Agent": "personal-dashboard contact@example.com", "Accept": "image/png,*/*"}
    _CARTO_MAX_TILES = 30  # sanity cap — a bad zoom pick should error, not fetch hundreds of tiles
    # CARTO's anonymous (no-key) raster tile endpoint now returns a valid,
    # correctly-typed PNG even without a key — it just has a repeated
    # "API key required" watermark stamped over the cartography instead of
    # the actual state/coastline/road lines. That's why this silently
    # "worked" (no fetch error, no code bug) while still visually showing
    # no lines. A free key removes the watermark; get one (no CARTO account
    # needed, ~1 minute) at https://carto.com/basemaps/apikey and set
    # CARTO_API_KEY. Runs without one — same graceful-when-unset pattern as
    # FMP_API_KEY above — but the tiles will carry that watermark until set.
    # Resolved via _load_carto_api_key() (env var, then carto_api_key.txt
    # fallback — see that function's docstring) rather than os.environ.get
    # directly, since the env-var-only path has been the actual recurring
    # failure point in practice, not this fetch/cache logic below it.
    _CARTO_API_KEY, _CARTO_API_KEY_SOURCE = _load_carto_api_key()

    @staticmethod
    def _lonlat_to_tilepx(lon, lat, zoom):
        """Fractional (x, y) pixel coordinates in this zoom's full tile
        mosaic (256px tiles, standard OSM/Web Mercator slippy-map
        convention: x grows eastward from the antimeridian, y grows
        southward from the north pole)."""
        import math
        lat = max(min(lat, 85.05112878), -85.05112878)  # Web Mercator's valid range
        n = 2.0 ** zoom
        x = (lon + 180.0) / 360.0 * n * 256.0
        lat_rad = math.radians(lat)
        y = (1.0 - math.log(math.tan(lat_rad) + 1.0 / math.cos(lat_rad)) / math.pi) / 2.0 * n * 256.0
        return x, y

    @staticmethod
    def _pick_carto_zoom(lon_min, lon_max, target_w):
        """Smallest zoom whose tile grid gives at least target_w pixels
        across the bbox's longitude span, so the final crop is a downscale
        (sharp) rather than an upscale (blurry). Capped to CARTO's
        documented 0-20 zoom range."""
        span = max(lon_max - lon_min, 1e-6)
        for z in range(2, 19):
            px_span = span / 360.0 * (2 ** z) * 256.0
            if px_span >= target_w:
                return z
        return 18

    @classmethod
    def _fetch_carto_tile(cls, z, x, y, style):
        """Fetch one 256x256 tile, trying each subdomain in turn. Raises
        if all of them fail."""
        last_err = None
        for sd in cls._CARTO_SUBDOMAINS:
            url = cls._CARTO_TILE_URL.format(s=sd, style=style, z=z, x=x, y=y)
            if cls._CARTO_API_KEY:
                url += f"?key={cls._CARTO_API_KEY}"
            try:
                req = urllib.request.Request(url, headers=cls._CARTO_HEADERS)
                data, ct = _fetch_with_deadline(req, ssl_ctx, 5, 8)
                if not data or len(data) < 100:
                    raise ValueError(f"tile {z}/{x}/{y}: empty response")
                if not (ct or '').startswith('image/'):
                    raise ValueError(f"tile {z}/{x}/{y}: non-image response (Content-Type={ct!r})")
                return data
            except Exception as e:
                last_err = e
                continue
        raise last_err or RuntimeError(f"tile {z}/{x}/{y} unavailable from any CARTO subdomain")

    @classmethod
    def _build_basemap_image(cls, lat, lon, w, h, carto_style):
        """Fetch and stitch the CARTO tiles covering _radar_bbox(lat,lon,w,h),
        crop to the exact bbox, resize to (w, h), and boost contrast/clarity.
        Returns PNG bytes."""
        from PIL import Image, ImageEnhance
        bbox = cls._radar_bbox(lat, lon, w, h)  # (lon_min, lat_min, lon_max, lat_max)
        zoom = cls._pick_carto_zoom(bbox[0], bbox[2], w)
        # y is inverted vs lat (Web Mercator y grows southward), so the
        # NORTH edge (lat_max) maps to the SMALLER y pixel coordinate.
        x0_px, y0_px = cls._lonlat_to_tilepx(bbox[0], bbox[3], zoom)  # top-left    (lon_min, lat_max)
        x1_px, y1_px = cls._lonlat_to_tilepx(bbox[2], bbox[1], zoom)  # bottom-right(lon_max, lat_min)
        tx0, ty0 = int(x0_px // 256), int(y0_px // 256)
        tx1, ty1 = int(x1_px // 256), int(y1_px // 256)
        n_tiles_side = int(2 ** zoom)
        tile_count = (tx1 - tx0 + 1) * (ty1 - ty0 + 1)
        if tile_count < 1 or tile_count > cls._CARTO_MAX_TILES:
            raise ValueError(f"basemap would need {tile_count} tiles at zoom {zoom} — bbox/zoom math is off")
        canvas = Image.new("RGB", ((tx1 - tx0 + 1) * 256, (ty1 - ty0 + 1) * 256))
        for ty in range(ty0, ty1 + 1):
            if not (0 <= ty < n_tiles_side):
                continue  # off the top/bottom of the mosaic — never happens for a US radar location
            for tx in range(tx0, tx1 + 1):
                wrapped_tx = tx % n_tiles_side  # antimeridian wrap, harmless no-op for US locations
                tile_data = cls._fetch_carto_tile(zoom, wrapped_tx, ty, carto_style)
                tile_img = Image.open(io.BytesIO(tile_data)).convert("RGB")
                canvas.paste(tile_img, ((tx - tx0) * 256, (ty - ty0) * 256))
        crop_box = (
            int(round(x0_px - tx0 * 256)),
            int(round(y0_px - ty0 * 256)),
            int(round(x1_px - tx0 * 256)),
            int(round(y1_px - ty0 * 256)),
        )
        cropped = canvas.crop(crop_box)
        resized = cropped.resize((w, h), Image.LANCZOS)
        # v2.9.54 — CARTO's Dark Matter tiles are legitimately dark (that's
        # the whole point of the style — this app's own dark theme is why
        # it was picked over a light basemap in the first place), but at
        # their as-served contrast the state/coastline borders, minor roads,
        # and city labels sit only ~30-75 RGB levels above the near-black
        # background — enough to exist, not enough to read comfortably,
        # reported as "almost too dark to see the details that are already
        # on the map." This isn't a wrong-layer bug like the old Esri saga
        # above (the cartography itself is correct and complete, per
        # v2.9.43/44) — it's a pure contrast/clarity tweak.
        #
        # Applied here (not via a client-side CSS filter) so it's baked into
        # the cached PNG once per basemap fetch rather than recomputed by
        # the browser on every paint, and so both surfaces that use this
        # same function — the modal's labeled dark_all map and the header's
        # unlabeled dark_nolabels mini-preview — get identical, consistent
        # treatment automatically, matching "similar" treatment as asked
        # for both.
        #
        # Contrast pivots around the image's own mean pixel value, and a
        # Dark Matter tile's mean sits close to its near-black background
        # (only a small fraction of pixels are line/label foreground) — so
        # increasing contrast pushes the already-bright foreground (borders,
        # roads, labels, water) UP more than it pushes the background down,
        # which is the opposite of what a flat brightness boost would do
        # (that would wash out the background too and fight the dark theme
        # instead of preserving it). Brightness is nudged up slightly on
        # top, and sharpness compensates for the softening the LANCZOS
        # resize above introduces on the thin one-pixel lines this basemap
        # is mostly made of. Factors were chosen by measuring exact pixel
        # values against a synthetic tile built from Dark Matter's real
        # documented palette (background/water/border/road/label swatches),
        # not eyeballed: at these settings the background samples a couple
        # RGB levels DARKER than the original (contrast pushes the
        # below-mean background down, not up — deepens the dark theme
        # slightly rather than washing it out), while border lines roughly
        # double their separation from the background (+64 -> +107 delta on
        # the red channel in that test), minor roads go from barely-there
        # (+34) to clearly present (+57), and labels go from readable-if-
        # you-look (+117) to comfortably legible (+176) — a real, measured
        # improvement in exactly the details reported as too hard to see,
        # with the background if anything reinforcing the dark theme rather
        # than lightening it.
        resized = ImageEnhance.Contrast(resized).enhance(1.40)
        resized = ImageEnhance.Brightness(resized).enhance(1.08)
        resized = ImageEnhance.Sharpness(resized).enhance(1.25)
        out = io.BytesIO()
        resized.save(out, format="PNG")
        return out.getvalue()

    def handle_radar_basemap(self):
        """Proxy a static basemap image for the same location/size a radar
        frame is requested at, so it can be layered underneath.

        IMPORTANT: every response below sends Cache-Control: no-store, even
        though this server already has its own internal cache (via
        _mempool_cache, keyed by lat/lon/size/style AND whether a CARTO key
        is configured — see cache_key below). That's deliberate, not an
        oversight: a long browser-side cache (this used to send
        `public, max-age=86400`) caused a real bug — a browser that loaded
        a watermarked tile before CARTO_API_KEY was set would keep serving
        that same broken image from ITS OWN cache for a full day,
        completely unaffected by fixing the key, restarting the proxy, or
        even reverting the whole file. No-store makes the server (whose own
        cache already self-invalidates correctly on key changes) the single
        source of truth, instead of two independent caches that can
        disagree.
        """
        params = parse_qs(urlparse(self.path).query)
        try:
            lat = float(params.get('lat', [None])[0])
            lon = float(params.get('lon', [None])[0])
        except (TypeError, ValueError):
            self.send_error(400, "lat and lon are required")
            return
        try:
            w = max(60, min(int(params.get('w', ['300'])[0] or 300), 900))
            h = max(60, min(int(params.get('h', ['220'])[0] or 220), 700))
        except ValueError:
            w, h = 300, 220
        style = (params.get('style', [''])[0] or '').strip().lower()
        plain = style == 'plain'
        carto_style = "dark_nolabels" if plain else "dark_all"
        source_tag = f"carto-{carto_style}"

        # cache key versioned (":v4:") so this fix isn't masked by a stale
        # 24h-cached watermarked image from before CARTO_API_KEY was set —
        # also folds in whether a key is actually configured right now, so
        # setting/unsetting CARTO_API_KEY self-invalidates immediately
        # instead of serving a stale watermarked (or stale keyed) tile for
        # up to a day after the env var changes.
        keyed_tag = 'keyed' if self._CARTO_API_KEY else 'unkeyed'
        # v2.9.54: bumped v4->v5 so the new contrast/brightness/sharpness
        # enhancement isn't masked by yesterday's already-cached (dimmer)
        # basemap PNGs sitting under the old key for up to 24h.
        cache_key = f"radar-basemap:{'plain' if plain else 'street'}:v5:{keyed_tag}:{round(lat,2)}:{round(lon,2)}:{w}x{h}"
        cached = _mempool_cache_get(cache_key, ttl=86400)
        if cached:
            data, ct, _src = cached
            self.send_response(200)
            self.send_header("Content-Type", ct or "image/png")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)
            return

        try:
            data = self._build_basemap_image(lat, lon, w, h, carto_style)
            ct = "image/png"
            _mempool_cache_set(cache_key, data, ct, source_tag)
            self.send_response(200)
            self.send_header("Content-Type", ct)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)
        except Exception as e:
            hint = " — run: pip install Pillow" if isinstance(e, ImportError) else ""
            print(f"[radar] basemap fetch failed for lat={lat} lon={lon}: {e}{hint}", flush=True)
            # Stale cache beats an error — a day-old basemap is still
            # correct (streets/borders don't move), unlike a stale radar frame.
            stale = _mempool_cache_get_stale(cache_key)
            if stale:
                print(f"[radar] basemap: serving stale cache for lat={lat} lon={lon}", flush=True)
                data, ct, _src = stale
                self.send_response(200)
                self.send_header("Content-Type", ct or "image/png")
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(data)
                return
            self.send_response(502)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": f"basemap unavailable: {e}"}).encode())


    # ── HRRR future radar (composite reflectivity model forecast) ──
    #
    # Companion to /radar-frame (past+live) and the disk archive above —
    # this covers the FUTURE side of the same timeline. /radar-future-meta
    # is cheap (schedule math only, no HRRR fetch) so the frontend can
    # check availability and get the exact target times before committing
    # to the heavier /radar-future-frame calls.
    def handle_radar_future_meta(self):
        if not HRRR_AVAILABLE:
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({
                "available": False,
                "reason": "HRRR dependencies not installed on this proxy (pygrib/numpy)",
            }).encode())
            return
        params = parse_qs(urlparse(self.path).query)
        try:
            lat = float(params.get('lat', [None])[0])
            lon = float(params.get('lon', [None])[0])
        except (TypeError, ValueError):
            self.send_error(400, "lat and lon are required")
            return
        now_dt = datetime.now(timezone.utc)
        for run_dt in _hrrr_candidate_runs(now_dt):
            targets = _hrrr_future_targets(run_dt, now_dt, total_minutes=180)
            if targets:
                self.json_response({
                    "available": True,
                    "frames": [int(t['valid_dt'].timestamp() * 1000) for t in targets],
                    "run_init_ms": int(run_dt.timestamp() * 1000),
                    "source": "NOAA HRRR (High-Resolution Rapid Refresh) — composite reflectivity model forecast",
                    "disclaimer": "Model forecast, not an observation — accuracy naturally decreases further out. Updates roughly hourly as new HRRR runs publish.",
                })
                return
        self.json_response({"available": False, "reason": "no usable HRRR run schedule could be built"})

    def handle_radar_future_frame(self):
        """Serve one HRRR-forecast PNG for a specific target time. All
        target times for a location are computed together (one run's worth
        of fetches) and cached; a per-location lock means concurrent
        requests for different steps of the SAME forecast share one
        computation instead of each triggering a redundant set of NOMADS
        fetches."""
        if not HRRR_AVAILABLE:
            self.send_response(503)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": "HRRR forecast not available on this proxy"}).encode())
            return
        params = parse_qs(urlparse(self.path).query)
        try:
            lat = float(params.get('lat', [None])[0])
            lon = float(params.get('lon', [None])[0])
            t_ms = int(params.get('t', [None])[0])
        except (TypeError, ValueError):
            self.send_error(400, "lat, lon and t are required")
            return
        try:
            w = max(60, min(int(params.get('w', ['300'])[0] or 300), 900))
            h = max(60, min(int(params.get('h', ['220'])[0] or 220), 700))
        except ValueError:
            w, h = 300, 220

        cache_key = f"hrrr-future:{round(lat,2)}:{round(lon,2)}:{w}x{h}"
        result = _hrrr_cache_get(cache_key)
        if result is None:
            lock = _hrrr_compute_lock(cache_key)
            with lock:
                result = _hrrr_cache_get(cache_key)
                if result is None:
                    try:
                        result = _compute_hrrr_future(lat, lon, w, h)
                        _hrrr_cache_set(cache_key, result)
                    except Exception as e:
                        print(f"[hrrr] compute failed for lat={lat} lon={lon}: {e}", flush=True)
                        self.send_response(502)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Access-Control-Allow-Origin", "*")
                        self.end_headers()
                        self.wfile.write(json.dumps({"error": f"HRRR forecast unavailable: {e}"}).encode())
                        return

        # Match the closest computed frame within a tolerance, rather than
        # requiring an exact millisecond match — the frontend gets exact
        # valid_ms values from /radar-future-meta so this should normally
        # be exact, but a tolerance avoids a hard failure over a rounding
        # difference between requests.
        match = None
        for f in result['frames']:
            if abs(f['valid_ms'] - t_ms) < 8 * 60 * 1000:
                match = f
                break
        if not match:
            self.send_response(404)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(json.dumps({"error": "requested time is not in this run's forecast schedule"}).encode())
            return

        data = match['png']
        self.send_response(200)
        self.send_header("Content-Type", "image/png")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cache-Control", "public, max-age=600")
        self.send_header("X-HRRR-Run-Init-Ms", str(result['run_init_ms']))
        self.send_header("X-HRRR-Valid-Ms", str(match['valid_ms']))
        self.end_headers()
        self.wfile.write(data)

    # ── Yahoo Finance quoteSummary (no-crumb approach, works from home IPs) ──

    # ── Yahoo Finance with proper crumb acquisition ───────────────────────────

    # ── Financial data via SEC EDGAR + Stockanalysis (no API key, no rate limits) ──

    def _fetch_json(self, url, headers=None, timeout=15):
        """Simple JSON fetch helper."""
        h = {"User-Agent": "Mozilla/5.0 (compatible; personal-dashboard/1.0)", "Accept": "application/json"}
        if headers:
            h.update(headers)
        req = urllib.request.Request(url, headers=h)
        with urllib.request.urlopen(req, context=ssl_ctx, timeout=timeout) as r:
            return json.loads(r.read())

    def _get_cik(self, sym):
        """Look up SEC CIK for a ticker symbol."""
        # company_tickers.json covers stocks AND ETFs
        tickers = self._fetch_json(
            "https://www.sec.gov/files/company_tickers.json",
            headers={"User-Agent": "personal-dashboard contact@example.com"}
        )
        sym_upper = sym.upper()
        for entry in tickers.values():
            if entry.get("ticker", "").upper() == sym_upper:
                return str(entry["cik_str"]).zfill(10)
        return None

    def _edgar_facts(self, cik):
        """Fetch company facts from SEC EDGAR."""
        return self._fetch_json(
            f"https://data.sec.gov/api/xbrl/companyfacts/CIK{cik}.json",
            headers={"User-Agent": "personal-dashboard contact@example.com"}
        )

    # Fallback chains: if primary concept has no data, try these alternates in order
    CONCEPT_FALLBACKS = {
        "Revenues": [
            "RevenueFromContractWithCustomerExcludingAssessedTax",
            "RevenueFromContractWithCustomerIncludingAssessedTax",
            "SalesRevenueNet",
            "SalesRevenueGoodsNet",
            "RevenuesNetOfInterestExpense",
            "RevenueFromContractWithCustomerProductAndServiceExcludingAssessedTax",
            "SubscriptionAndCirculationRevenue",
            "LicenseAndServiceRevenue",
            "ServiceRevenue",
            "ProductRevenue",
            "SoftwareLicenseRevenue",
        ],
        "GrossProfit": [
            "GrossProfitLoss",
        ],
        "SellingGeneralAndAdministrativeExpense": [
            "GeneralAndAdministrativeExpense",
            "SellingAndMarketingExpense",
            "SellingExpense",
        ],
    }

    def _get_tagged_values(self, facts, concept, unit="USD", n=8, annual=False):
        """Extract recent values for an XBRL concept, sorted newest-first.
        Falls back to alternate XBRL concepts if the primary returns no data."""
        concepts_to_try = [concept] + self.CONCEPT_FALLBACKS.get(concept, [])
        entries = None
        for c in concepts_to_try:
            try:
                candidate = facts["facts"]["us-gaap"][c]["units"][unit]
                if candidate:
                    entries = candidate
                    break
            except (KeyError, TypeError):
                continue
        if not entries:
            return []
        # Filter to 10-Q (quarterly) or 10-K (annual), dedupe by end date
        form = "10-K" if annual else "10-Q"

        def _filter_entries(ents, strict_period=True):
            seen = {}
            for e in ents:
                if e.get("form") != form:
                    continue
                end = e.get("end", "")
                start = e.get("start", "")
                # For annual: only keep full-year periods (end-start >= 340 days)
                if annual and strict_period and start and end:
                    try:
                        import datetime as dt_mod
                        d_end = dt_mod.date.fromisoformat(end)
                        d_start = dt_mod.date.fromisoformat(start)
                        days = (d_end - d_start).days
                        if days < 340:
                            continue  # skip quarterly/transitional filings in 10-K
                    except Exception:
                        pass
                # Pick the most recent filing for each period end
                if end not in seen or e.get("filed", "") > seen[end].get("filed", ""):
                    seen[end] = e
            return sorted(seen.values(), key=lambda x: x["end"], reverse=True)

        out = _filter_entries(entries, strict_period=True)

        # If annual and the most recent known period is more than ~15 months old,
        # retry without the 340-day filter — some companies file annual revenue
        # as a shorter stub period when changing fiscal year or company structure
        if annual and out:
            import datetime as dt_mod
            most_recent = dt_mod.date.fromisoformat(out[0]["end"])
            today = dt_mod.date.today()
            if (today - most_recent).days > 450:
                out_relaxed = _filter_entries(entries, strict_period=False)
                if out_relaxed and out_relaxed[0]["end"] > out[0]["end"]:
                    out = out_relaxed

        ends_found = [x["end"] for x in out[:n]]
        return out[:n]

    def _raw(self, val, fmt=None):
        if val is None: return None
        return {"raw": float(val), "fmt": fmt or str(val)}

    def _period_label(self, entry, annual=False):
        """Make a readable period label from an XBRL entry."""
        end = entry.get("end","")
        if annual:
            return end[:4]
        # Quarter: derive from end date
        try:
            import datetime
            d = datetime.date.fromisoformat(end)
            q = (d.month - 1) // 3 + 1
            return f"{d.year}Q{q}"
        except:
            return end[:7]

    def _build_stmt_rows(self, concept_map, facts, annual=False, n=4):
        """
        concept_map: list of (yf_field_name, xbrl_concept, unit)
        Returns list of dicts keyed by yf_field_name, plus 'endDate' and 'label'.
        Uses majority-vote on end dates to avoid stray outlier periods.
        """
        import datetime
        from collections import Counter
        raw_data = {}
        end_votes = Counter()  # count how many concepts have data for each end date
        for yf_key, concept, unit in concept_map:
            rows = self._get_tagged_values(facts, concept, unit=unit, n=n*2, annual=annual)
            raw_data[yf_key] = {r["end"]: r["val"] for r in rows}
            for end in raw_data[yf_key]:
                end_votes[end] += 1

        # Only keep end dates that have data for at least 2 concepts (majority vote)
        # This eliminates stray dates from concepts with unusual filing periods
        min_votes = max(2, len(concept_map) // 4)
        valid_ends = [end for end, count in end_votes.items() if count >= min_votes]
        ends = sorted(valid_ends, reverse=True)[:n]

        stmts = []
        for end in ends:
            try:
                ts = int(datetime.datetime.strptime(end, "%Y-%m-%d").timestamp())
            except:
                ts = 0
            s = {"endDate": {"raw": ts, "fmt": end}}
            for yf_key, _, _ in concept_map:
                v = raw_data[yf_key].get(end)
                s[yf_key] = self._raw(v) if v is not None else None
            # Derive totalRevenue from grossProfit + costOfRevenue when missing.
            # Some companies (e.g. MSTR post-rebrand) omit the Revenues XBRL tag
            # in their annual 10-K but do file GrossProfit and CostOfRevenue.
            if s.get("totalRevenue") is None:
                gp = s.get("grossProfit")
                cor = s.get("costOfRevenue")
                if gp is not None and cor is not None:
                    derived = gp["raw"] + cor["raw"]
                    s["totalRevenue"] = self._raw(derived)
                elif gp is not None:
                    # CostOfRevenue also missing — use GrossProfit as floor estimate
                    # only if we have no revenue at all (better than a blank)
                    s["totalRevenue"] = self._raw(gp["raw"])
            stmts.append(s)
        return stmts

    def handle_financials(self):
        params = parse_qs(urlparse(self.path).query)
        sym = params.get('sym', [''])[0].strip().upper()
        cat = params.get('cat', [''])[0].strip().lower()
        if not sym:
            self.send_error(400, "Missing sym"); return

        KNOWN_ETFS = {
            'QQQ','SPY','IVV','VOO','VTI','VGT','VUG','VIG','VYM','VXUS','VEA','VWO',
            'BND','AGG','GLD','SLV','IAU','TLT','HYG','LQD','ARKK','ARKG','ARKW',
            'ARKF','ARKQ','XLK','XLF','XLE','XLV','XLU','XLI','XLB','XLP','XLY','XLRE',
            'IWM','IWF','IWD','IJH','IJR','EFA','EEM','VNQ','SCHD','JEPI','JEPQ','SPHD',
            'DGRO','NOBL','DIVO','QYLD','RYLD','XYLD','PFFD','PFF','GOVT','TIPS',
            'BNDX','BSV','BIV','BLV','VCIT','VCSH','VMBS','MBB','EMB','USHY','SHYG',
        }
        is_etf = cat in ('etf', 'mutualfund') or sym in KNOWN_ETFS

        try:
            if is_etf:
                result = self._etf_holdings(sym, cat)
                self.json_response({"quoteSummary": {"result": [result], "error": None}})
            else:
                result = self._stock_financials(sym, cat)
                self.json_response({"quoteSummary": {"result": [result], "error": None}})
        except Exception as e:
            import traceback
            print(f"[Financials] {sym} exception: {traceback.format_exc()}")
            self.json_response({"quoteSummary": {"result": None, "error": str(e)}})

    def _etf_holdings(self, sym, cat):
        """Fetch ETF top holdings. Uses provider APIs + SEC EDGAR N-PORT as fallback."""
        holdings = []

        # ── Source 1: iShares/BlackRock JSON API (reliable, official) ──────────────
        ISHARES_IDS = {
            "IVV":"239726","AGG":"239458","EFA":"239623","EEM":"239637","HYG":"239565",
            "LQD":"239566","TLT":"239454","IWM":"239710","IJH":"239763","IJR":"239774",
            "IWF":"239730","IWD":"239712","MBB":"239453","GOVT":"239468","USHY":"288700",
        }
        if not holdings and sym in ISHARES_IDS:
            try:
                fund_id = ISHARES_IDS[sym]
                url = (f"https://www.ishares.com/us/products/{fund_id}/"
                       f"fund.ajax.getHoldings.json?fileType=json&dataType=fund&startRow=0&endRow=25")
                data = self._fetch_json(url, headers={
                    "Referer": "https://www.ishares.com/",
                    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36",
                })
                for row in (data.get("aaData") or [])[:25]:
                    ticker = (row[0] or "").strip()
                    name   = (row[1] or "").strip()
                    try:
                        pct = float(str(row[5] or "0").replace("%","").replace(",",""))
                    except Exception:
                        pct = 0.0
                    if ticker or name:
                        holdings.append({
                            "symbol": ticker, "holdingName": name,
                            "holdingPercent": {"raw": pct/100, "fmt": f"{pct:.2f}%"},
                        })
                print(f"[ETF] iShares: {len(holdings)} for {sym}")
            except Exception as e:
                print(f"[ETF] iShares failed for {sym}: {e}")

        # ── Source 2: Invesco JSON API (QQQ, QQQM, RSP, SQQQ, etc.) ─────────────
        INVESCO_SLUGS = {
            "QQQ":"qqq","QQQM":"qqqm","RSP":"rsp","SQQQ":"sqqq","TQQQ":"tqqq",
            "ARKK":"arkk","ARKG":"arkg","ARKW":"arkw","ARKF":"arkf","ARKQ":"arkq",
        }
        if not holdings and sym in INVESCO_SLUGS:
            try:
                slug = INVESCO_SLUGS[sym]
                url  = f"https://www.invesco.com/us/financial-products/etfs/holdings/main/holdings/0/{slug}/0/ALL/ALL"
                req  = urllib.request.Request(url, headers={
                    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36",
                    "Accept": "application/json, text/plain, */*",
                    "Referer": "https://www.invesco.com/",
                })
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=12) as r:
                    raw = r.read().decode("utf-8", errors="replace")
                data = json.loads(raw)
                rows = data if isinstance(data, list) else (data.get("holdings") or data.get("data") or [])
                for h in rows[:25]:
                    pct = float(h.get("weighting") or h.get("weight") or h.get("percentage") or 0)
                    holdings.append({
                        "symbol": h.get("ticker") or h.get("symbol") or "",
                        "holdingName": h.get("name") or h.get("secDesc") or "",
                        "holdingPercent": {"raw": pct/100, "fmt": f"{pct:.2f}%"},
                    })
                print(f"[ETF] Invesco: {len(holdings)} for {sym}")
            except Exception as e:
                print(f"[ETF] Invesco failed for {sym}: {e}")

        # ── Source 3: Vanguard investor API ──────────────────────────────────────
        VANGUARD_SYMS = {"VTI","VGT","VUG","VIG","VYM","VOO","VXUS","VEA","VWO",
                         "BND","BNDX","VNQ","VCIT","VCSH","VMBS","VGK","VPL","SCHD"}
        if not holdings and sym in VANGUARD_SYMS:
            try:
                url = (f"https://investor.vanguard.com/investment-products/etfs/"
                       f"profile/api/{sym}/portfolio-holding-details")
                req = urllib.request.Request(url, headers={
                    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36",
                    "Accept": "application/json, text/plain, */*",
                    "Referer": f"https://investor.vanguard.com/investment-products/etfs/profile/{sym}",
                    "Origin": "https://investor.vanguard.com",
                })
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=12) as r:
                    data = json.loads(r.read())
                rows = (data.get("holdingDetails", {}).get("equityHoldings") or
                        data.get("holdingDetails", {}).get("bondHoldings") or
                        data.get("equityHoldings") or data.get("holdings") or [])
                for h in rows[:25]:
                    pct = float(h.get("percentWeight") or h.get("pctWeight") or h.get("weight") or 0)
                    holdings.append({
                        "symbol": h.get("ticker") or h.get("symbol") or "",
                        "holdingName": h.get("longName") or h.get("name") or h.get("secDesc") or "",
                        "holdingPercent": {"raw": pct/100, "fmt": f"{pct:.2f}%"},
                    })
                print(f"[ETF] Vanguard: {len(holdings)} for {sym}")
            except Exception as e:
                print(f"[ETF] Vanguard failed for {sym}: {e}")

        # ── Source 4: SEC EDGAR N-PORT (official filings, always free, no rate limits) ──
        if not holdings:
            try:
                holdings = self._etf_nport(sym)
            except Exception as e:
                print(f"[ETF] N-PORT failed for {sym}: {e}")

        print(f"[ETF] {sym}: {len(holdings)} holdings total")
        return {
            "_cat": cat,
            "quoteType": {"quoteType": "ETF"},
            "topHoldings": {
                "holdings": holdings,
                "stockPosition": {"raw": 0.0, "fmt": "0%"},
                "bondPosition":  {"raw": 0.0, "fmt": "0%"},
                "cashPosition":  {"raw": 0.0, "fmt": "0%"},
                "otherPosition": {"raw": 0.0, "fmt": "0%"},
            }
        }

    def _etf_nport(self, sym):
        """Fetch ETF holdings via SEC EDGAR: first try N-PORT, then stockanalysis HTML."""
        holdings = []

        # Try stockanalysis.com HTML table scrape (fast, no auth needed)
        try:
            req = urllib.request.Request(
                f"https://stockanalysis.com/etf/{sym.lower()}/holdings/",
                headers={
                    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Safari/605.1.15",
                    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Referer": "https://stockanalysis.com/etf/",
                }
            )
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=12) as r:
                html = r.read().decode("utf-8", errors="replace")

            # Parse the holdings table - stockanalysis renders an HTML <table>
            # Find the table with holdings data
            table_m = re.search(r'<table[^>]*>(.*?)</table>', html, re.DOTALL)
            if table_m:
                rows = re.findall(r'<tr[^>]*>(.*?)</tr>', table_m.group(1), re.DOTALL)
                for row in rows[1:26]:  # skip header
                    cells = re.findall(r'<td[^>]*>(.*?)</td>', row, re.DOTALL)
                    if len(cells) >= 3:
                        # cols: rank, name(link), symbol, weight%, shares, value
                        raw_name = re.sub(r'<[^>]+>', '', cells[1] if len(cells) > 1 else '').strip()
                        raw_sym  = re.sub(r'<[^>]+>', '', cells[2] if len(cells) > 2 else '').strip()
                        raw_pct  = re.sub(r'<[^>]+>', '', cells[3] if len(cells) > 3 else '').strip()
                        raw_pct  = raw_pct.replace('%','').replace(',','').strip()
                        try:
                            pct = float(raw_pct)
                        except Exception:
                            continue
                        if (raw_sym or raw_name) and pct > 0:
                            holdings.append({
                                "symbol": raw_sym,
                                "holdingName": raw_name,
                                "holdingPercent": {"raw": pct/100, "fmt": f"{pct:.2f}%"},
                            })
            if holdings:
                print(f"[ETF] stockanalysis HTML: {len(holdings)} for {sym}")
                return holdings
        except Exception as e:
            print(f"[ETF] stockanalysis HTML failed for {sym}: {e}")

        # Fall back to SEC N-PORT filing
        try:
            cik = self._get_cik(sym)
            if not cik:
                print(f"[ETF N-PORT] No CIK for {sym}")
                return []
            cik_str = str(int(cik))  # strip leading zeros for URL path

            sub_url = f"https://data.sec.gov/submissions/CIK{cik}.json"
            req = urllib.request.Request(sub_url, headers={"User-Agent": "personal-dashboard contact@example.com"})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=10) as r:
                subs = json.loads(r.read())

            filings = subs.get("filings", {}).get("recent", {})
            forms   = filings.get("form", [])
            accnums = filings.get("accessionNumber", [])

            nport_idx = next((i for i, f in enumerate(forms) if f in ("N-PORT-P", "N-PORT")), None)
            if nport_idx is None:
                print(f"[ETF N-PORT] No N-PORT filing for {sym}")
                return []

            accnum     = accnums[nport_idx]
            accnum_nd  = accnum.replace("-", "")
            idx_url    = f"https://www.sec.gov/Archives/edgar/data/{cik_str}/{accnum_nd}/{accnum}-index.json"
            req = urllib.request.Request(idx_url, headers={"User-Agent": "personal-dashboard contact@example.com"})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=10) as r:
                idx = json.loads(r.read())

            xml_file = next(
                (d["name"] for d in idx.get("directory", {}).get("item", [])
                 if d.get("name","").endswith(".xml")), None
            )
            if not xml_file:
                return []

            xml_url = f"https://www.sec.gov/Archives/edgar/data/{cik_str}/{accnum_nd}/{xml_file}"
            req = urllib.request.Request(xml_url, headers={"User-Agent": "personal-dashboard contact@example.com"})
            with urllib.request.urlopen(req, context=ssl_ctx, timeout=15) as r:
                xml = r.read().decode("utf-8", errors="replace")

            inv_blocks = re.findall(r'<invstOrSec>(.*?)</invstOrSec>', xml, re.DOTALL)

            def xt(block, tag):
                m = re.search(rf'<{tag}>(.*?)</{tag}>', block)
                return m.group(1).strip() if m else ""

            total_m = re.search(r'<netAssets>([\d.]+)</netAssets>', xml)
            total_assets = float(total_m.group(1)) if total_m else 0

            raw = []
            for blk in inv_blocks:
                name  = xt(blk, "name")
                ticker = xt(blk, "ticker")
                pct_s  = xt(blk, "pctVal")
                val_s  = xt(blk, "valUSD") or xt(blk, "val")
                try:
                    pct = float(pct_s) if pct_s else 0
                    val = float(val_s) if val_s else 0
                except Exception:
                    pct, val = 0, 0
                if name and (pct > 0 or val > 0):
                    raw.append({"symbol": ticker, "holdingName": name, "pct": pct, "val": val})

            raw.sort(key=lambda x: x["val"] if x["val"] else x["pct"], reverse=True)
            for h in raw[:25]:
                p = h["pct"]
                holdings.append({
                    "symbol": h["symbol"],
                    "holdingName": h["holdingName"],
                    "holdingPercent": {"raw": p/100, "fmt": f"{p:.2f}%"},
                })
            print(f"[ETF N-PORT] {sym}: {len(holdings)} from SEC filing")
        except Exception as e:
            print(f"[ETF N-PORT] {sym} error: {e}")

        return holdings
    def _stock_financials(self, sym, cat):
        """Fetch stock financials from SEC EDGAR (free, official data)."""
        import concurrent.futures

        # Step 1: get CIK
        cik = self._get_cik(sym)
        if not cik:
            raise ValueError(f"Could not find SEC CIK for {sym}")
        print(f"[Financials STOCK] {sym} CIK={cik}")

        # Step 2: fetch company facts
        facts = self._edgar_facts(cik)

        # Step 3: build financial statements
        # Income statement concepts
        income_concepts_q = [
            ("totalRevenue",              "Revenues",                   "USD"),
            ("costOfRevenue",             "CostOfRevenue",              "USD"),
            ("grossProfit",               "GrossProfit",                "USD"),
            ("researchDevelopment",       "ResearchAndDevelopmentExpense", "USD"),
            ("sellingGeneralAdministrative", "SellingGeneralAndAdministrativeExpense", "USD"),
            ("operatingIncome",           "OperatingIncomeLoss",        "USD"),
            ("netIncome",                 "NetIncomeLoss",              "USD"),
        ]
        # Add EPS - shares separate
        eps_concepts = [
            ("basicEPS",   "EarningsPerShareBasic",   "USD/shares"),
            ("dilutedEPS", "EarningsPerShareDiluted", "USD/shares"),
        ]

        balance_concepts = [
            ("cash",                     "CashAndCashEquivalentsAtCarryingValue", "USD"),
            ("shortTermInvestments",     "ShortTermInvestments",                  "USD"),
            ("netReceivables",           "AccountsReceivableNetCurrent",          "USD"),
            ("totalCurrentAssets",       "AssetsCurrent",                         "USD"),
            ("totalAssets",              "Assets",                                "USD"),
            ("totalCurrentLiabilities",  "LiabilitiesCurrent",                   "USD"),
            ("longTermDebt",             "LongTermDebt",                          "USD"),
            ("totalLiabilities",         "Liabilities",                           "USD"),
            ("totalStockholderEquity",   "StockholdersEquity",                    "USD"),
            ("retainedEarnings",         "RetainedEarningsAccumulatedDeficit",    "USD"),
        ]

        cashflow_concepts = [
            ("netIncome",                            "NetIncomeLoss",                                          "USD"),
            ("depreciation",                         "DepreciationDepletionAndAmortization",                   "USD"),
            ("totalCashFromOperatingActivities",     "NetCashProvidedByUsedInOperatingActivities",             "USD"),
            ("capitalExpenditures",                  "PaymentsToAcquirePropertyPlantAndEquipment",             "USD"),
            ("totalCashflowsFromInvestingActivities","NetCashProvidedByUsedInInvestingActivities",             "USD"),
            ("dividendsPaid",                        "PaymentsOfDividends",                                    "USD"),
            ("totalCashFromFinancingActivities",     "NetCashProvidedByUsedInFinancingActivities",             "USD"),
            ("changeInCash",                         "CashCashEquivalentsRestrictedCashAndRestrictedCashEquivalentsPeriodIncreaseDecreaseIncludingExchangeRateEffect", "USD"),
        ]

        def build(concepts, annual=False, n=4):
            return self._build_stmt_rows(concepts, facts, annual=annual, n=n)

        # Run quarterly and annual builds
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
            f_inc_q  = ex.submit(build, income_concepts_q + eps_concepts, False, 5)
            f_inc_a  = ex.submit(build, income_concepts_q + eps_concepts, True,  4)
            f_bal_q  = ex.submit(build, balance_concepts,  False, 5)
            f_bal_a  = ex.submit(build, balance_concepts,  True,  4)
            f_cf_q   = ex.submit(build, cashflow_concepts, False, 5)
            f_cf_a   = ex.submit(build, cashflow_concepts, True,  4)
            inc_q, inc_a = f_inc_q.result(), f_inc_a.result()
            bal_q, bal_a = f_bal_q.result(), f_bal_a.result()
            cf_q,  cf_a  = f_cf_q.result(),  f_cf_a.result()

        # Build EPS chart data from income quarterly
        quarterly_eps = []
        for s in reversed(inc_q):
            actual_eps = s.get("basicEPS") or s.get("dilutedEPS")
            if actual_eps:
                label = self._period_label({"end": s["endDate"]["fmt"]})
                quarterly_eps.append({
                    "date":     label,
                    "actual":   actual_eps,
                    "estimate": None,
                })

        # Build annual EPS — use actual per-share values, NOT net income
        annual_eps = []
        for s in reversed(inc_a):
            actual_eps = s.get("basicEPS") or s.get("dilutedEPS")
            if actual_eps:
                annual_eps.append({
                    "date":     s["endDate"]["fmt"][:4],
                    "actual":   actual_eps,
                    "estimate": None,
                })

        # Revenue/earnings chart data
        def earn_rows(stmts, annual=False):
            rows = []
            for s in reversed(stmts):
                end = s["endDate"]["fmt"]
                rev = s.get("totalRevenue")
                net = s.get("netIncome")
                label = end[:4] if annual else self._period_label({"end": end})
                rows.append({"date": label, "revenue": rev, "earnings": net})
            return rows

        result = {
            "_cat": cat,
            "quoteType": {"quoteType": "EQUITY"},
            "earnings": {
                "earningsChart": {
                    "quarterly": quarterly_eps[-8:],
                    "yearly":    annual_eps[-8:],
                    "currentQuarterEstimate": None,
                },
                "financialsChart": {
                    "quarterly": earn_rows(inc_q),
                    "yearly":    earn_rows(inc_a, annual=True),
                },
            },
            "incomeStatementHistoryQuarterly": {"incomeStatementHistory": inc_q},
            "incomeStatementHistory":          {"incomeStatementHistory": inc_a},
            "balanceSheetHistoryQuarterly":    {"balanceSheetStatements": bal_q},
            "balanceSheetHistory":             {"balanceSheetStatements": bal_a},
            "cashflowStatementHistoryQuarterly": {"cashflowStatements": cf_q},
            "cashflowStatementHistory":          {"cashflowStatements": cf_a},
            "topHoldings": {"holdings": []},
        }
        print(f"[Financials STOCK] {sym}: inc_q={len(inc_q)}, bal_q={len(bal_q)}, cf_q={len(cf_q)}, eps={len(quarterly_eps)}")
        return result


    def send_error_json(self, obj):
        body = json.dumps(obj).encode()
        self.wfile.write(body)

    def _parse_rss_items(self, raw):
        """Parse an RSS 2.0 body into a list of news item dicts. Shared by
        both the Yahoo Finance and Google News sources below -- both use
        the same standard <item><title>/<link>/<pubDate>/<description> shape,
        and both usually include a <source> tag with the real publisher
        name. Parsing that separately from the title/link matters most for
        Google News, whose <link> is an opaque news.google.com redirect
        rather than a direct publisher URL, so it can't be used on its own
        to show an accurate source in the UI the way Yahoo's direct links
        can."""
        items = []
        for item in re.findall(r'<item>(.*?)</item>', raw, re.S):
            def tag(t, it=item):
                m = re.search(fr'<{t}[^>]*>(?:<!\[CDATA\[)?(.*?)(?:\]\]>)?</{t}>', it, re.S)
                return m.group(1).strip() if m else ''
            title = html.unescape(tag('title'))
            link_m = re.search(r'<link/>\s*(https?://[^\s<]+)', item, re.S)
            link = link_m.group(1).strip() if link_m else tag('link')
            pub = tag('pubDate')
            desc = html.unescape(re.sub(r'<[^>]+>', '', tag('description')))[:200]
            source = html.unescape(tag('source'))
            # Google News appends " - Publisher" to the title itself on top
            # of the separate <source> tag; drop the redundant suffix so the
            # UI isn't showing the same publisher name twice.
            if source and title.endswith(f' - {source}'):
                title = title[:-(len(source) + 3)].strip()
            if title:
                d = {'title': title, 'link': link, 'pub': pub, 'desc': desc}
                if source:
                    d['source'] = source
                items.append(d)
            if len(items) >= 12: break
        return items

    def _fetch_yahoo_asset_news(self, sym):
        """
        Fetch recent news for an asset symbol via Yahoo Finance RSS.
        Returns a list of item dicts (possibly empty). Raises on hard failure.

        Headers matter here: a bare "Mozilla/5.0" UA with no Accept/Referer
        gets silently stalled/blocked by Yahoo's bot detection on this feeds
        subdomain far more often than on the query1/query2 JSON endpoints —
        the same browser-shaped header set already used successfully
        elsewhere in this file (fetch_v8_chart's HDR, handle_news's
        DEFAULT_FEED_UA) fixes that.
        """
        from urllib.parse import quote as uq
        rss_url = f"https://feeds.finance.yahoo.com/rss/2.0/headline?s={uq(sym)}&region=US&lang=en-US"
        headers = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
            "Accept": "application/rss+xml,application/xml,text/xml,*/*",
            "Accept-Language": "en-US,en;q=0.9",
            "Referer": "https://finance.yahoo.com",
        }
        req = urllib.request.Request(rss_url, headers=headers)
        _t0 = _time.monotonic()
        with urllib.request.urlopen(req, context=ssl_ctx, timeout=_ASSET_NEWS_YAHOO_TIMEOUT) as r:
            status = r.status
            raw = r.read().decode('utf-8', errors='replace')
        elapsed = _time.monotonic() - _t0
        items = self._parse_rss_items(raw)
        if not items:
            snippet = raw.strip().replace('\n', ' ')[:200]
            print(f"[asset-news] {sym}: yahoo-rss HTTP {status} in {elapsed:.2f}s, 0 items parsed, body[:200]={snippet!r}")
        return items

    def _fetch_google_news_asset_news(self, query):
        """
        Secondary news source, tried only when Yahoo's RSS feed comes back
        empty (or fails) for a symbol. Google News' consumer RSS search --
        https://news.google.com/rss/search?q=... -- needs no API key and no
        crumb/cookie (a completely different, much less locked-down auth
        model than Yahoo's v7/v10 JSON endpoints), and is a long-established,
        stable way to get a headline feed for an arbitrary search term,
        which also makes it work for things Yahoo's ticker-only RSS never
        covered anyway, like indices/futures/bonds (^GSPC, GC=F, ^TYX).

        Known trade-off, worth being upfront about: Google News RSS <link>
        values are opaque news.google.com/rss/articles/... redirects, not
        direct publisher URLs. The headline/source/date shown in the list is
        accurate regardless, but tapping through to read the full article
        via handle_reader's server-side fetch may not always resolve --
        Google's redirect can land on an interstitial that needs a real
        browser's JS to complete the hop to the actual article, which this
        server can't execute. handle_reader's existing "Couldn't extract
        article content" + "Open in Browser" fallback already covers that
        gracefully (a real browser tab's JS engine can follow it fine).
        """
        from urllib.parse import quote as uq
        url = f"https://news.google.com/rss/search?q={uq(query)}&hl=en-US&gl=US&ceid=US:en"
        headers = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36",
            "Accept": "application/rss+xml,application/xml,text/xml,*/*",
            "Accept-Language": "en-US,en;q=0.9",
        }
        req = urllib.request.Request(url, headers=headers)
        _t0 = _time.monotonic()
        with urllib.request.urlopen(req, context=ssl_ctx, timeout=_ASSET_NEWS_GOOGLE_TIMEOUT) as r:
            status = r.status
            raw = r.read().decode('utf-8', errors='replace')
        elapsed = _time.monotonic() - _t0
        items = self._parse_rss_items(raw)
        if not items:
            snippet = raw.strip().replace('\n', ' ')[:200]
            print(f"[asset-news] google-news query={query!r}: HTTP {status} in {elapsed:.2f}s, 0 items parsed, body[:200]={snippet!r}")
        return items

    def handle_asset_news(self):
        """Thin catch-all wrapper around _handle_asset_news_inner. However
        unlikely, ANY unexpected exception in the real fetch/parse/cache
        logic below -- not just the ones already anticipated and handled
        inline -- must still end in a valid HTTP response; letting one
        escape here would drop the connection with nothing sent at all,
        which the browser surfaces as a network error ("News unavailable"),
        indistinguishable from a genuine timeout. Belt-and-suspenders on top
        of the inline try/excepts below, not a replacement for them."""
        try:
            self._handle_asset_news_inner()
        except Exception as e:
            print(f"[asset-news] unexpected error in handle_asset_news: {e}")
            traceback.print_exc()
            try:
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Access-Control-Allow-Origin", "*")
                self.end_headers()
                self.wfile.write(json.dumps({'items': [], 'error': str(e)}).encode())
            except Exception:
                pass  # connection likely already gone; nothing more we can do

    def _handle_asset_news_inner(self):
        """Fetch recent news for an asset symbol: Yahoo Finance RSS first,
        falling back to a Google News search only if Yahoo comes back empty
        or fails outright, with a short cache so a transient failure of BOTH
        sources doesn't blank out news that was just shown."""
        params = parse_qs(urlparse(self.path).query)
        sym = params.get('sym', [''])[0].strip()
        name = params.get('name', [''])[0].strip()
        if not sym:
            self.send_response(400); self.end_headers(); return

        now = _time.monotonic()
        with _asset_news_cache_lock:
            cached = _asset_news_cache.get(sym)
        if cached and (now - cached[0]) < _ASSET_NEWS_TTL:
            self._send_asset_news_json(sym, cached[1])
            return

        # A friendly display name (frontend-supplied, e.g. "Strategy" for
        # MSTR, or "S&P 500" for ^GSPC) makes a far better Google News search
        # term than the raw ticker; fall back to a small built-in table for
        # common non-equity symbols, then to the raw ticker as a last resort.
        query = name or _ASSET_NEWS_FRIENDLY_NAMES.get(sym.upper(), sym)

        req_t0 = _time.monotonic()
        items = []
        hard_error = None
        try:
            items = self._fetch_yahoo_asset_news(sym)
        except Exception as e:
            hard_error = e
            print(f"[asset-news] {sym}: yahoo-rss failed after {_time.monotonic()-req_t0:.2f}s ({e}), trying Google News fallback")

        if not items:
            gn_t0 = _time.monotonic()
            try:
                gn_items = self._fetch_google_news_asset_news(query)
                if gn_items:
                    items = gn_items
                    hard_error = None  # recovered via fallback
            except Exception as e2:
                print(f"[asset-news] {sym}: google-news fallback also failed after {_time.monotonic()-gn_t0:.2f}s ({e2})")
                if hard_error is None:
                    hard_error = e2

        print(f"[asset-news] {sym}: total lookup took {_time.monotonic()-req_t0:.2f}s, {len(items)} item(s)")

        if items:
            with _asset_news_cache_lock:
                _asset_news_cache[sym] = (now, items)
            self._send_asset_news_json(sym, items)
            return

        if hard_error is not None:
            # Both sources genuinely errored (as opposed to reaching Yahoo/
            # Google fine and both legitimately having nothing) -- prefer a
            # stale cached copy over blanking the section out entirely.
            if cached:
                print(f"[asset-news] {sym}: both sources failed, serving stale cache")
                self._send_asset_news_json(sym, cached[1])
            else:
                print(f"[asset-news] {sym}: both sources failed, nothing cached: {hard_error}")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Access-Control-Allow-Origin", "*")
                self.end_headers()
                self.wfile.write(json.dumps({'items': [], 'error': str(hard_error)}).encode())
            return

        # Both sources responded successfully and genuinely have nothing for
        # this symbol -- cache the empty result too (still just the short
        # TTL) so a symbol with no real news doesn't force a fresh live hit
        # to both APIs on every single modal-open.
        with _asset_news_cache_lock:
            _asset_news_cache[sym] = (now, items)
        self._send_asset_news_json(sym, items)

    def _send_asset_news_json(self, sym, items):
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(json.dumps({'items': items, 'sym': sym}).encode())

    # ── ESPN sports endpoints (module-level helpers: _SPORTS_* / _sports_fetch above) ──

    def _sports_send(self, body, stale=False):
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cache-Control", "no-store")
        if stale:
            self.send_header("X-Sports-Stale", "1")
        self.end_headers()
        self.wfile.write(body)

    def _sports_error(self, kind, lg, e):
        print(f"[sports] {kind} ({lg}) failed with no cache: {e}", flush=True)
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(json.dumps({"_error": str(e), "_kind": kind, "_league": lg}).encode())

    def _sports_diag(self):
        """/sports-diag — open this in a browser tab to see which ESPN hosts this machine can reach."""
        res = {}
        for name, url in (('site.api.espn.com', 'https://site.api.espn.com/apis/site/v2/sports/hockey/nhl/scoreboard'),
                          ('site.web.api.espn.com', 'https://site.web.api.espn.com/apis/site/v2/sports/hockey/nhl/scoreboard')):
            t0 = _time.time()
            try:
                req = urllib.request.Request(url, headers={"User-Agent": _SPORTS_UAS[1], "Accept": "application/json"})
                data, _ct = _fetch_with_deadline(req, ssl_ctx, 8, 10)
                obj = json.loads(data.decode('utf-8', 'replace'))
                res[name] = {"ok": 'events' in obj, "bytes": len(data), "events": len(obj.get('events', [])),
                             "seconds": round(_time.time() - t0, 2)}
            except Exception as e:
                res[name] = {"ok": False, "error": str(e), "seconds": round(_time.time() - t0, 2)}
        res["recently_failed_hosts"] = sorted(_sports_bad_hosts)
        self._sports_send(json.dumps(res, indent=2).encode())

    def handle_sports(self):
        """Single dispatcher for every /sports-* route.
        /sports-scoreboard?league=&dates=YYYYMMDD     /sports-teams?league=
        /sports-team?league=&id=                      /sports-schedule?league=&id=[&season=]
        /sports-roster?league=&id=                    /sports-teamstats?league=&id=
        /sports-standings?league=                     /sports-rankings?league=
        /sports-summary?league=&event=                /sports-news?league=[&id=teamId]"""
        parsed = urlparse(self.path)
        route = parsed.path[len('/sports-'):]
        params = parse_qs(parsed.query)
        g = lambda k: (params.get(k, [''])[0] or '').strip()
        if route == 'diag':
            self._sports_diag()
            return
        if route == 'ncaarank':
            self._sports_send(json.dumps(_ncaa_rank_response()).encode('utf-8'))
            return
        if route == 'cbbstats':
            _k = 'team' if g('kind') == 'team' else 'individual'
            self._sports_send(json.dumps(_ncaa_stats_response(_k, 25 if g('top') else 0)).encode('utf-8'))
            return
        if route == 'oppdiag':
            _lg = (g('league') or 'nfl').lower()
            if not _SPORTS_ID_RE.match(g('id') or '0'):
                self.send_error(400, "bad id"); return
            self._sports_send(_sports_oppdiag(_lg, g('id') or '19'))
            return
        if route == 'cbbdiag':
            self._sports_send(_sports_cbbdiag())
            return
        if route == 'oddsdiag':
            _lg = (g('league') or 'nhl').lower()
            _cl = lambda v: re.sub(r"[^A-Za-z0-9 .&'-]", '', v or '')[:60]
            self._sports_send(_sports_oddsdiag(_lg, g('dates') if _SPORTS_DATES_RE.match(g('dates') or 'x') else '', _cl(g('awayname')), _cl(g('homename'))))
            return
        if route == 'odds':
            _lg = g('league').lower()
            _d = g('dates') if _SPORTS_DATES_RE.match(g('dates') or 'x') else ''
            _clean = lambda v: re.sub(r"[^A-Za-z0-9 .&'-]", '', v or '')[:60]
            self._sports_send(json.dumps(_sports_odds(_lg, _clean(g('away')), _clean(g('home')), _clean(g('awayname')), _clean(g('homename')), _d)).encode('utf-8'))
            return
        if route == 'statsdiag':
            _lg = (g('league') or 'nhl').lower()
            if _lg not in _SPORTS_PATHS or not re.match(r"^[A-Za-z0-9.&'-]{1,12}$", g('abbr') or 'x') or not _SPORTS_ID_RE.match(g('id') or '0'):
                self.send_error(400, "bad params"); return
            self._sports_send(_sports_statsdiag(_lg, g('id'), g('abbr') or 'nyr'))
            return
        lg = g('league').lower()
        path = _SPORTS_PATHS.get(lg)
        if not path:
            self.send_error(400, "unknown league (use nhl, nfl, mlb, nba, ncaaf, ncaab, ncaabaseball)")
            return
        tid, eid = (g('id') or g('team')), g('event')
        if tid and not _SPORTS_ID_RE.match(tid):
            self.send_error(400, "bad id")
            return
        if eid and not _SPORTS_ID_RE.match(eid):
            self.send_error(400, "bad event")
            return
        try:
            if route == 'scoreboard':
                dates = g('dates')
                if dates and not _SPORTS_DATES_RE.match(dates):
                    self.send_error(400, "bad dates")
                    return
                q = ['limit=400']
                if lg in _SPORTS_GROUPS:
                    q.append('groups=' + _SPORTS_GROUPS[lg])
                if dates:
                    q.append('dates=' + dates)
                base = f"{_SPORTS_SITE}/{path}/scoreboard"
                urls = [base + '?' + '&'.join(q)]
                if lg in _SPORTS_GROUPS:     # fall back to the bare scoreboard
                    urls.append(base + ('?dates=' + dates if dates else ''))
                body, stale = _sports_fetch('scoreboard', urls, _SPORTS_TTL['scoreboard'],
                                            lambda o: isinstance(o, dict) and 'events' in o)
            elif route == 'teams':
                base = f"{_SPORTS_SITE}/{path}/teams"
                urls = []
                if lg in _SPORTS_GROUPS:
                    urls.append(base + '?limit=1000&groups=' + _SPORTS_GROUPS[lg])
                urls.append(base + '?limit=1000')
                urls.append(f"{_SPORTS_WEB}/site/v2/sports/{path}/teams?limit=1000")   # alternate ESPN host
                body, stale = _sports_fetch('teams', urls, _SPORTS_TTL['teams'],
                                            lambda o: isinstance(o, dict) and 'sports' in o)
            elif route == 'team':
                if not tid:
                    self.send_error(400, "id required"); return
                body, stale = _sports_fetch('team', f"{_SPORTS_SITE}/{path}/teams/{tid}", _SPORTS_TTL['team'],
                                            lambda o: isinstance(o, dict) and 'team' in o)
            elif route == 'schedule':
                if not tid:
                    self.send_error(400, "id required"); return
                url = f"{_SPORTS_SITE}/{path}/teams/{tid}/schedule"
                season, stype = g('season'), g('seasontype')
                qs = []
                if season and re.match(r'^[0-9]{4}$', season):
                    qs.append('season=' + season)
                if stype and re.match(r'^[1-4]$', stype):     # 2 = regular season, 3 = postseason (bowls / playoffs)
                    qs.append('seasontype=' + stype)
                if qs:
                    url += '?' + '&'.join(qs)
                body, stale = _sports_fetch('schedule', url, _SPORTS_TTL['schedule'],
                                            lambda o: isinstance(o, dict) and 'events' in o)
            elif route == 'roster':
                if not tid:
                    self.send_error(400, "id required"); return
                body, stale = _sports_fetch('roster', f"{_SPORTS_SITE}/{path}/teams/{tid}/roster", _SPORTS_TTL['roster'],
                                            lambda o: isinstance(o, dict) and 'athletes' in o)
            elif route == 'teamstats':
                if not tid:
                    self.send_error(400, "id required"); return
                urls = [f"{_SPORTS_SITE}/{path}/teams/{tid}/statistics",
                        f"{_SPORTS_WEB}/common/v3/sports/{path}/teams/{tid}/statistics"]
                body, stale = _sports_fetch('teamstats', urls, _SPORTS_TTL['teamstats'],
                                            lambda o: _sports_find_key(o, 'categories'))
            elif route in ('playerstats', 'teamstatsall'):
                cat = g('category').lower()
                if cat and not re.match(r'^[a-z]{1,24}$', cat):
                    self.send_error(400, "bad category"); return
                kind = 'byathlete' if route == 'playerstats' else 'byteam'
                q = 'region=us&lang=en&contentorigin=espn&isqualified=false&page=1&limit=' + ('300' if tid else '100')
                if tid and route == 'playerstats':
                    q += '&team=' + tid
                if cat:
                    q += '&category=' + cat
                if lg in _SPORTS_GROUPS and route == 'teamstatsall':
                    q += '&groups=' + _SPORTS_GROUPS[lg]
                urls = [f"{_SPORTS_WEB}/common/v3/sports/{path}/statistics/{kind}?{q}"]
                want = 'athletes' if route == 'playerstats' else 'teams'
                abbr, tname = g('abbr'), g('name')
                if abbr and not re.match(r"^[A-Za-z0-9 .&'-]{1,40}$", abbr):
                    abbr = ''
                if tname and not re.match(r"^[A-Za-z0-9 .&'()-]{1,60}$", tname):
                    tname = ''
                if route == 'playerstats' and not tid and g('scope') == 'all':
                    # league leaders need EVERY player (one 100-row page of ESPN's default order misses most leaders)
                    body, stale = _sports_team_players(path, '', '', '', cat, keep_all=True)
                elif tid and route == 'playerstats':
                    # ESPN ignores team= on this endpoint -> page through everything and keep only this team
                    body, stale = _sports_team_players(path, tid, abbr, tname, cat)
                else:
                    body, stale = _sports_fetch(route, urls, _SPORTS_TTL['teamstats'],
                                                lambda o: isinstance(o, dict) and isinstance(o.get(want), list))
            elif route == 'standings':
                # ESPN's "site/v2" standings is a stub (just a link) for most leagues; the real
                # tables live under /apis/v2. level=3 expands conference -> division.
                urls = [f"{_SPORTS_V2}/{path}/standings?level=3",
                        f"{_SPORTS_V2}/{path}/standings",
                        f"{_SPORTS_SITE}/{path}/standings"]
                body, stale = _sports_fetch('standings', urls, _SPORTS_TTL['standings'],
                                            lambda o: isinstance(o, dict) and bool(o.get('children')))
            elif route == 'rankings':
                body, stale = _sports_fetch('rankings', f"{_SPORTS_SITE}/{path}/rankings", _SPORTS_TTL['rankings'],
                                            lambda o: isinstance(o, dict) and 'rankings' in o)
            elif route == 'summary':
                if not eid:
                    self.send_error(400, "event required"); return
                body, stale = _sports_fetch('summary', f"{_SPORTS_SITE}/{path}/summary?event={eid}", _SPORTS_TTL['summary'],
                                            lambda o: isinstance(o, dict) and ('header' in o or 'boxscore' in o))
                body = _sports_summary_with_odds(body, path, eid)
            elif route == 'statspage':
                if not tid:
                    self.send_error(400, "id required"); return
                abbr = g('abbr')
                if not re.match(r"^[A-Za-z0-9.&'-]{1,12}$", abbr or ''):
                    self.send_error(400, "abbr required"); return
                view = g('view').lower()
                body, stale = _sports_statspage(lg, tid, abbr, view)
            elif route == 'news':
                url = f"{_SPORTS_SITE}/{path}/news?limit=50"
                if tid:
                    url += '&team=' + tid
                body, stale = _sports_fetch('news', url, _SPORTS_TTL['news'],
                                            lambda o: isinstance(o, dict) and 'articles' in o)
            else:
                self.send_error(404, "unknown sports route")
                return
            self._sports_send(body, stale)
        except Exception as e:
            self._sports_error(route, lg, e)

    def handle_primal_stats(self):
        """
        Fetch follower/following counts using Primal's WebSocket cache API.
        This is the same method Primal and Damus use internally.
        Falls back to nostr.band REST API if WebSocket fails.
        """
        params = parse_qs(urlparse(self.path).query)
        pubkey = params.get('pubkey', [''])[0].strip()
        if not pubkey:
            self.send_response(400); self.end_headers(); return
        import json as _json
        import socket
        import base64
        import hashlib
        import struct
        import threading

        def ws_primal_stats(pubkey, timeout=8):
            """
            Connect to Primal's cache WebSocket and request user_profile_stats.
            Tries cache0, cache1, cache2 in parallel — returns first that works.
            """
            import os as _os
            import threading as _threading

            def try_host(host):
                # Primal moved the cache WS endpoint from /v1 to /cache — but individual
                # cache hosts have been seen answering on only one of the two paths, so
                # try /cache first and fall back to /v1 (and vice versa) before giving
                # up on the host. Without the fallback, one wrong-path guess silently
                # zeroed out the most accurate follower-count source.
                primary = '/cache' if host.endswith('primal.net') else '/v1'
                secondary = '/v1' if primary == '/cache' else '/cache'
                r = _try_host_path(host, primary)
                if r.get('followers_count') or r.get('follows_count'):
                    return r
                r2 = _try_host_path(host, secondary)
                for k in ('followers_count', 'follows_count'):
                    if (r2.get(k) or 0) > (r.get(k) or 0):
                        r[k] = r2[k]
                return r

            def _try_host_path(host, path):
                port = 443
                key = base64.b64encode(_os.urandom(16)).decode()
                handshake = (
                    f"GET {path} HTTP/1.1\r\n"
                    f"Host: {host}\r\n"
                    f"Upgrade: websocket\r\n"
                    f"Connection: Upgrade\r\n"
                    f"Sec-WebSocket-Key: {key}\r\n"
                    f"Sec-WebSocket-Version: 13\r\n"
                    f"Origin: https://primal.net\r\n"
                    f"User-Agent: Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36\r\n\r\n"
                )
                try:
                    raw_sock = socket.create_connection((host, port), timeout=timeout)
                    sock = ssl_ctx.wrap_socket(raw_sock, server_hostname=host)
                    sock.sendall(handshake.encode())
                    resp = b''
                    while b'\r\n\r\n' not in resp:
                        chunk = sock.recv(1024)
                        if not chunk: break
                        resp += chunk
                    if b'101' not in resp:
                        sock.close()
                        print(f"[Primal WS] {host}: upgrade failed: {resp[:100]}")
                        return {}

                    def ws_send(sock, data):
                        payload = data.encode('utf-8')
                        mask_key = b'\x00\x00\x00\x00'
                        length = len(payload)
                        if length < 126:
                            header = bytes([0x81, 0x80 | length]) + mask_key
                        elif length < 65536:
                            header = bytes([0x81, 0xFE]) + struct.pack('>H', length) + mask_key
                        else:
                            header = bytes([0x81, 0xFF]) + struct.pack('>Q', length) + mask_key
                        masked = bytes(b ^ mask_key[i % 4] for i, b in enumerate(payload))
                        sock.sendall(header + masked)

                    def ws_recv_frame(sock):
                        hdr = b''
                        while len(hdr) < 2: hdr += sock.recv(2 - len(hdr))
                        opcode = hdr[0] & 0x0F
                        masked = (hdr[1] & 0x80) != 0
                        length = hdr[1] & 0x7F
                        if length == 126:
                            ext = b''
                            while len(ext) < 2: ext += sock.recv(2 - len(ext))
                            length = struct.unpack('>H', ext)[0]
                        elif length == 127:
                            ext = b''
                            while len(ext) < 8: ext += sock.recv(8 - len(ext))
                            length = struct.unpack('>Q', ext)[0]
                        if masked:
                            mk = b''
                            while len(mk) < 4: mk += sock.recv(4 - len(mk))
                        data = b''
                        while len(data) < length:
                            chunk = sock.recv(min(4096, length - len(data)))
                            if not chunk: break
                            data += chunk
                        if masked:
                            data = bytes(b ^ mk[i % 4] for i, b in enumerate(data))
                        return opcode, data.decode('utf-8', errors='replace')

                    req_id = 'stats-' + pubkey[:8]
                    # Send user_follower_count FIRST — this gives the true count directly.
                    # user_profile_stats is a secondary source.
                    msg = _json.dumps(["REQ", req_id, {"cache": ["user_follower_count", {"pubkey": pubkey}]}])
                    ws_send(sock, msg)
                    req_id2 = req_id + 'ps'
                    msg2 = _json.dumps(["REQ", req_id2, {"cache": ["user_profile_stats", {"pubkey": pubkey}]}])
                    ws_send(sock, msg2)

                    stats = {}
                    sock.settimeout(timeout)
                    try:
                        for _ in range(50):
                            opcode, text = ws_recv_frame(sock)
                            if opcode == 8: break
                            if opcode != 1: continue
                            try:
                                m = _json.loads(text)
                            except:
                                continue
                            if not isinstance(m, list) or len(m) < 2:
                                continue
                            if m[0] == 'EOSE':
                                # Track which REQ subscriptions have completed
                                eose_set = stats.setdefault('_eose', set())
                                if len(m) > 1: eose_set.add(m[1])
                                both_eose = req_id in eose_set and req_id2 in eose_set
                                if both_eose or (stats.get('followers_count') and stats.get('follows_count')):
                                    break
                                continue
                            if m[0] == 'EVENT' and len(m) >= 3:
                                ev = m[2]
                                if not isinstance(ev, dict): continue
                                if ev.get('kind') == 10000133:
                                    try:
                                        content_raw = ev.get('content', '{}')
                                        content = _json.loads(content_raw) if isinstance(content_raw, str) else content_raw
                                        # user_follower_count returns {"count": N}
                                        # user_profile_stats returns {"followers_count": N, "follows_count": N, ...}
                                        cnt = content.get('count')
                                        if cnt and int(cnt) > 0:
                                            stats['followers_count'] = int(cnt)
                                            print(f"[Primal WS] {host} user_follower_count for {pubkey[:8]}: {cnt}")
                                        fc = content.get('followers_count') or content.get('follower_count') or 0
                                        fwc = content.get('follows_count') or content.get('following_count') or 0
                                        if fc and int(fc) > stats.get('followers_count', 0): stats['followers_count'] = int(fc)
                                        if fwc: stats['follows_count'] = int(fwc)
                                        print(f"[Primal WS] {host} got kind:10000133 for {pubkey[:8]}: content={_json.dumps(content)[:200]}")
                                        if stats.get('followers_count') and stats.get('follows_count'):
                                            break
                                    except Exception as pe:
                                        print(f"[Primal WS] parse error: {pe}")
                    except socket.timeout:
                        print(f"[Primal WS] {host}: timeout after {timeout}s, stats so far: {stats}")

                    stats.pop('_eose', None)  # remove internal tracking key before returning
                    print(f"[Primal WS] {host} final stats for {pubkey[:8]}: {stats}")
                    try: sock.close()
                    except: pass
                    return stats
                except Exception as e:
                    print(f"[Primal WS] {host}: connection error: {e}")
                    return {}

            # Try all cache servers in parallel, return first non-empty result
            results = [{}, {}, {}]
            hosts = ['cache0.primal.net', 'cache1.primal.net', 'cache2.primal.net']
            threads = [_threading.Thread(target=lambda i=i,h=h: results.__setitem__(i, try_host(h)), daemon=True)
                       for i,h in enumerate(hosts)]
            for t in threads: t.start()
            # Wait up to timeout for first good result
            deadline = _time.time() + timeout
            while _time.time() < deadline:
                for r in results:
                    if r.get('followers_count'):
                        return r
                _time.sleep(0.1)
            # Return best result even if incomplete
            return max(results, key=lambda r: r.get('followers_count') or 0)

        def nostr_band_stats(pubkey):
            """Fetch from nostr.band REST API — logs all fields to diagnose follower count cap."""
            try:
                req = urllib.request.Request(
                    f"https://api.nostr.band/v0/stats/profile/{pubkey}",
                    headers={"User-Agent": "Mozilla/5.0", "Accept": "application/json"}
                )
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=7) as r:
                    data = _json.loads(r.read().decode('utf-8', errors='replace'))
                nb = data.get('stats', {}).get(pubkey, {})
                if not nb:
                    nb = data.get('stats', {})
                # Log EVERYTHING so we can see what nostr.band actually returns
                print(f"[nostr.band] raw stats for {pubkey[:8]}: {_json.dumps(nb)[:500]}")
                result = {}
                for fld in ('followers_pubkey_count', 'followers_count', 'follower_count',
                            'pub_followers_pubkey_count', 'pub_following_count', 'new_followers_count'):
                    v = nb.get(fld)
                    if v is not None and int(v) > 0:
                        result['followers_count'] = int(v)
                        print(f"[nostr.band] followers via '{fld}' = {v} for {pubkey[:8]}")
                        break
                for fld in ('pub_following_pubkey_count', 'follows_count', 'following_count',
                            'following_pubkey_count', 'follows_pubkey_count'):
                    v = nb.get(fld)
                    if v is not None and int(v) > 0:
                        result['follows_count'] = int(v)
                        break
                return result
            except Exception as e:
                print(f"[nostr.band] failed for {pubkey[:8]}: {e}")
                return {}

        def primal_rest_stats(pubkey):
            """
            Try Primal's REST API endpoint for profile stats.
            This is the simplest approach — no WebSocket needed.
            """
            try:
                # Primal's undocumented but stable REST endpoint
                body = _json.dumps(["user_profile_stats", {"pubkey": pubkey}]).encode()
                req = urllib.request.Request(
                    "https://api.primal.net/v1",
                    data=body,
                    headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0"}
                )
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=8) as r:
                    raw = r.read().decode('utf-8', errors='replace')
                data = _json.loads(raw)
                print(f"[Primal REST v1] raw response for {pubkey[:8]}: {raw[:300]}")
                # Response is array of Nostr events; find kind 10000133
                result = {}
                items = data if isinstance(data, list) else []
                for item in items:
                    if isinstance(item, dict) and item.get('kind') == 10000133:
                        try:
                            c = _json.loads(item.get('content', '{}'))
                            print(f"[Primal REST v1] kind:10000133 content keys: {list(c.keys())}")
                            # Try all possible field names
                            for fld in ('followers_count','follower_count','followersCount','followers'):
                                if c.get(fld):
                                    result['followers_count'] = int(c[fld])
                                    break
                            for fld in ('follows_count','following_count','followingCount','following'):
                                if c.get(fld):
                                    result['follows_count'] = int(c[fld])
                                    break
                        except Exception as pe:
                            print(f"[Primal REST v1] parse error: {pe}")
                if result:
                    print(f"[Primal REST v1] stats for {pubkey[:8]}: {result}")
                else:
                    print(f"[Primal REST v1] no kind:10000133 found for {pubkey[:8]}, items: {len(items)}, kinds: {[i.get('kind') for i in items[:5] if isinstance(i,dict)]}")
                return result
            except Exception as e:
                print(f"[Primal REST v1] failed for {pubkey[:8]}: {e}")
                return {}

        def primal_rest_stats_v2(pubkey):
            """
            Try Primal's user_follower_count endpoint.
            Also try their newer API format used by primal.net web app.
            """
            result = {}
            
            # Attempt 1: user_follower_count via api.primal.net/v1
            try:
                body = _json.dumps(["user_follower_count", {"pubkey": pubkey}]).encode()
                req = urllib.request.Request(
                    "https://api.primal.net/v1",
                    data=body,
                    headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0"}
                )
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=8) as r:
                    raw = r.read().decode('utf-8', errors='replace')
                print(f"[Primal REST v2] user_follower_count for {pubkey[:8]}: {raw[:200]}")
                data = _json.loads(raw)
                items = data if isinstance(data, list) else []
                for item in items:
                    if isinstance(item, dict):
                        c = item.get('content')
                        if isinstance(c, str):
                            try: c = _json.loads(c)
                            except: pass
                        if isinstance(c, dict):
                            for fld in ('count','followers_count','follower_count'):
                                if c.get(fld):
                                    result['followers_count'] = int(c[fld])
                                    break
                        elif isinstance(c, (int, float)) and c:
                            result['followers_count'] = int(c)
                        # Also check top-level content that IS the count
                        if not result.get('followers_count'):
                            cnt = item.get('cnt') or item.get('count')
                            if cnt: result['followers_count'] = int(cnt)
            except Exception as e:
                print(f"[Primal REST v2] user_follower_count failed for {pubkey[:8]}: {e}")

            if result:
                print(f"[Primal REST v2] stats for {pubkey[:8]}: {result}")
            return result

        try:
            stats = {}

            # Run all four sources in parallel — nostr.band REST, Primal REST v1, Primal REST v2 (alt), Primal WebSocket
            import threading as _t
            nb_result = {}
            pr_result = {}
            pr2_result = {}
            ws_result = {}

            def _nb():
                try: nb_result.update(nostr_band_stats(pubkey))
                except: pass

            def _pr():
                try: pr_result.update(primal_rest_stats(pubkey))
                except: pass

            def _pr2():
                try: pr2_result.update(primal_rest_stats_v2(pubkey))
                except: pass

            def _ws():
                try: ws_result.update(ws_primal_stats(pubkey, timeout=9))
                except: pass

            # NIP-45 COUNT via relay.nostr.band WebSocket — exact count, no cap
            nip45_result = {}
            def _nip45():
                try:
                    import os as _os2
                    nip45_key = base64.b64encode(_os2.urandom(16)).decode()
                    nip45_handshake = (
                        f"GET / HTTP/1.1\r\n"
                        f"Host: relay.nostr.band\r\n"
                        f"Upgrade: websocket\r\n"
                        f"Connection: Upgrade\r\n"
                        f"Sec-WebSocket-Key: {nip45_key}\r\n"
                        f"Sec-WebSocket-Version: 13\r\n"
                        f"Origin: https://nostr.band\r\n"
                        f"User-Agent: Mozilla/5.0\r\n\r\n"
                    )
                    raw = socket.create_connection(('relay.nostr.band', 443), timeout=8)
                    sock2 = ssl_ctx.wrap_socket(raw, server_hostname='relay.nostr.band')
                    sock2.sendall(nip45_handshake.encode())
                    resp2 = b''
                    while b'\r\n\r\n' not in resp2:
                        c2 = sock2.recv(1024)
                        if not c2: break
                        resp2 += c2
                    if b'101' not in resp2:
                        sock2.close(); return
                    sub_id = 'cnt-' + pubkey[:8]
                    count_msg = _json.dumps(['COUNT', sub_id, {'kinds': [3], '#p': [pubkey]}])
                    payload = count_msg.encode('utf-8')
                    mk = b'\x00\x00\x00\x00'
                    ln = len(payload)
                    if ln < 126: hdr2 = bytes([0x81, 0x80|ln]) + mk
                    elif ln < 65536: hdr2 = bytes([0x81, 0xFE]) + struct.pack('>H', ln) + mk
                    else: hdr2 = bytes([0x81, 0xFF]) + struct.pack('>Q', ln) + mk
                    sock2.sendall(hdr2 + bytes(b ^ mk[i%4] for i,b in enumerate(payload)))
                    sock2.settimeout(7)
                    for _ in range(10):
                        hdr3 = b''
                        while len(hdr3) < 2: hdr3 += sock2.recv(2-len(hdr3))
                        opc = hdr3[0] & 0x0F
                        ln2 = hdr3[1] & 0x7F
                        if ln2 == 126:
                            ext2 = b''
                            while len(ext2) < 2: ext2 += sock2.recv(2-len(ext2))
                            ln2 = struct.unpack('>H', ext2)[0]
                        elif ln2 == 127:
                            ext2 = b''
                            while len(ext2) < 8: ext2 += sock2.recv(8-len(ext2))
                            ln2 = struct.unpack('>Q', ext2)[0]
                        dat2 = b''
                        while len(dat2) < ln2:
                            c3 = sock2.recv(min(4096, ln2-len(dat2)))
                            if not c3: break
                            dat2 += c3
                        if opc != 1: break
                        m2 = _json.loads(dat2.decode('utf-8', errors='replace'))
                        if isinstance(m2, list) and m2[0] == 'COUNT' and len(m2) >= 3:
                            cnt2 = m2[2].get('count') if isinstance(m2[2], dict) else None
                            if cnt2 is not None:
                                nip45_result['followers_count'] = int(cnt2)
                                print(f"[NIP-45 COUNT] relay.nostr.band: {pubkey[:8]} has {cnt2} followers")
                            break
                        elif isinstance(m2, list) and m2[0] in ('EOSE', 'NOTICE'):
                            break
                    sock2.close()
                except Exception as e:
                    print(f"[NIP-45 COUNT] failed for {pubkey[:8]}: {e}")

            threads = [_t.Thread(target=f, daemon=True) for f in (_nb, _pr, _pr2, _ws, _nip45)]
            for t in threads: t.start()
            # nostr.band and Primal REST are fast (HTTP); WS takes longer
            threads[0].join(timeout=8)
            threads[1].join(timeout=8)
            threads[2].join(timeout=8)
            threads[3].join(timeout=10)
            threads[4].join(timeout=8)

            # Take the HIGHEST follower count from any source.
            # nip45_result is DELIBERATELY excluded from the merge: relay.nostr.band's
            # NIP-45 COUNT response is capped (500), which corrupts a highest-wins merge
            # — the client already removed it for the same reason. It's kept above purely
            # as a diagnostic log line.
            def _best_count(key):
                best = 0
                for src in (nb_result, pr_result, pr2_result, ws_result):
                    try:
                        v = int(src.get(key) or 0)
                        if v > best:
                            best = v
                    except: pass
                return best or None

            fc = _best_count('followers_count')
            fwc = _best_count('follows_count')
            if fc: stats['followers_count'] = fc
            if fwc: stats['follows_count'] = fwc

            print(f"[primal-stats] {pubkey[:8]}: followers={stats.get('followers_count')} "
                  f"following={stats.get('follows_count')} "
                  f"(nb={nb_result.get('followers_count')} "
                  f"pr={pr_result.get('followers_count')} "
                  f"pr2={pr2_result.get('followers_count')} "
                  f"ws={ws_result.get('followers_count')} "
                  f"nip45={nip45_result.get('followers_count')})")

            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(_json.dumps(stats).encode())
        except Exception as e:
            print(f"[primal-stats] error: {e}")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(_json.dumps({}).encode())

    def handle_primal_notes(self):
        """
        Fetch user notes (posts + replies) via Primal's cache server.
        Returns all kind:1 events for the given pubkey as a JSON array.
        This is used specifically to find replies for prolific posters like TFTC
        where relay-based queries with limit:N miss old replies.
        """
        params = parse_qs(urlparse(self.path).query)
        pubkey = params.get('pubkey', [''])[0].strip()
        notes_type = params.get('type', ['replies'])[0]  # 'replies' or 'posts'
        if not pubkey:
            self.send_response(400); self.end_headers(); return
        import json as _json
        import socket, base64, struct, os as _os, threading as _threading

        def fetch_primal_notes(pubkey, notes_type='replies', timeout=10):
            """Fetch user notes from Primal cache via WebSocket."""
            # For posts: use Primal cache servers first (support "feed" cache type for profile posts)
            # then standard NIP-01 relays as fallbacks
            # For replies: use Primal cache servers (support user_replies cache type)
            if notes_type == 'posts':
                hosts = ['cache0.primal.net', 'relay.damus.io', 'nos.lol']
                relay_path = '/v1'  # cache0 uses /v1; relay.damus.io and nos.lol use /
            else:
                hosts = ['cache0.primal.net', 'cache1.primal.net', 'cache2.primal.net']
                relay_path = '/v1'
            all_events = []
            events_lock = _threading.Lock()

            def try_host(host):
                # Primal cache servers use /v1 path; standard relays use /
                path = '/cache' if host.endswith('primal.net') else '/'
                port = 443
                key = base64.b64encode(_os.urandom(16)).decode()
                handshake = (
                    f"GET {path} HTTP/1.1\r\n"
                    f"Host: {host}\r\n"
                    f"Upgrade: websocket\r\n"
                    f"Connection: Upgrade\r\n"
                    f"Sec-WebSocket-Key: {key}\r\n"
                    f"Sec-WebSocket-Version: 13\r\n"
                    f"Origin: https://primal.net\r\n"
                    f"User-Agent: Mozilla/5.0\r\n\r\n"
                )
                try:
                    raw_sock = socket.create_connection((host, port), timeout=timeout)
                    sock = ssl_ctx.wrap_socket(raw_sock, server_hostname=host)
                    sock.sendall(handshake.encode())
                    resp = b''
                    while b'\r\n\r\n' not in resp:
                        chunk = sock.recv(1024)
                        if not chunk: break
                        resp += chunk
                    if b'101' not in resp:
                        sock.close(); return []

                    def ws_send(s, data):
                        payload = data.encode('utf-8')
                        mk = b'\x00\x00\x00\x00'
                        ln = len(payload)
                        if ln < 126: hdr = bytes([0x81, 0x80|ln]) + mk
                        elif ln < 65536: hdr = bytes([0x81, 0xFE]) + struct.pack('>H', ln) + mk
                        else: hdr = bytes([0x81, 0xFF]) + struct.pack('>Q', ln) + mk
                        s.sendall(hdr + bytes(b ^ mk[i%4] for i,b in enumerate(payload)))

                    def ws_recv(s):
                        hdr = b''
                        while len(hdr) < 2: hdr += s.recv(2-len(hdr))
                        opcode = hdr[0] & 0x0F
                        masked = (hdr[1] & 0x80) != 0
                        ln = hdr[1] & 0x7F
                        if ln == 126:
                            ext = b''
                            while len(ext) < 2: ext += s.recv(2-len(ext))
                            ln = struct.unpack('>H', ext)[0]
                        elif ln == 127:
                            ext = b''
                            while len(ext) < 8: ext += s.recv(8-len(ext))
                            ln = struct.unpack('>Q', ext)[0]
                        if masked:
                            mk2 = b''
                            while len(mk2) < 4: mk2 += s.recv(4-len(mk2))
                        data = b''
                        while len(data) < ln:
                            chunk = s.recv(min(4096, ln-len(data)))
                            if not chunk: break
                            data += chunk
                        if masked: data = bytes(b ^ mk2[i%4] for i,b in enumerate(data))
                        return opcode, data.decode('utf-8', errors='replace')

                    req_id = 'notes-' + pubkey[:8]
                    if notes_type == 'replies':
                        # Primal cache: user_replies returns replies made BY this user
                        msg = _json.dumps(["REQ", req_id, {"cache": ["user_replies", {"pubkey": pubkey, "limit": 200}]}])
                    elif host in ('cache0.primal.net', 'cache1.primal.net', 'cache2.primal.net'):
                        # Primal cache "feed" with pubkey = posts authored by this specific user
                        # This is exactly what primal.net uses on profile pages
                        msg = _json.dumps(["REQ", req_id, {"cache": ["feed", {"pubkey": pubkey, "limit": 200}]}])
                    else:
                        # Standard NIP-01 REQ for normal relays
                        msg = _json.dumps(["REQ", req_id, {"kinds": [1], "authors": [pubkey], "limit": 200}])
                    ws_send(sock, msg)

                    local_events = []
                    sock.settimeout(timeout)
                    try:
                        for _ in range(6000):  # enough for limit:5000 + metadata events
                            opcode, text = ws_recv(sock)
                            if opcode == 8: break
                            if opcode != 1: continue
                            try:
                                m = _json.loads(text)
                                if not isinstance(m, list) or len(m) < 2: continue
                                if m[0] == 'EOSE': break
                                if m[0] == 'EVENT' and len(m) >= 3:
                                    ev = m[2]
                                    if isinstance(ev, dict) and ev.get('kind') == 1 and ev.get('pubkey') == pubkey:
                                        local_events.append(ev)
                            except: pass
                    except socket.timeout:
                        print(f"[Primal notes] {host}: timeout, got {len(local_events)} events")
                    finally:
                        try: sock.close()
                        except: pass
                    return local_events
                except Exception as e:
                    print(f"[Primal notes] {host}: error: {e}")
                    return []

            results = [[], [], []]
            threads = [_threading.Thread(target=lambda i=i, h=h: results.__setitem__(i, try_host(h)), daemon=True)
                       for i, h in enumerate(hosts)]
            for t in threads: t.start()
            deadline = import_time() + timeout
            for t in threads:
                remaining = max(0.1, deadline - import_time())
                t.join(timeout=remaining)
            # Return the largest result set
            return max(results, key=len)

        def import_time():
            import time; return time.time()

        try:
            events = fetch_primal_notes(pubkey, notes_type)
            print(f"[primal-notes] {pubkey[:8]} type={notes_type}: got {len(events)} events")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(_json.dumps(events).encode())
        except Exception as e:
            print(f"[primal-notes] error: {e}")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(_json.dumps([]).encode())

    def address_string(self):
        # Override to skip reverse DNS lookup — prevents 15s hangs on macOS
        return self.client_address[0]

    def log_message(self, format, *args):
        print(f"[Monitor Proxy] {self.client_address[0]} - {format % args}")

class ThreadingHTTPServer(ThreadingMixIn, http.server.HTTPServer):
    """Handle each request in its own thread — prevents Yahoo/news fetches from blocking each other."""
    daemon_threads = True

if __name__ == "__main__":
    print(f"")
    print(f"  🖥️  Monitor The Situation — Proxy Server")
    print(f"  ─────────────────────────────────────────")
    print(f"  Dashboard → http://127.0.0.1:{PORT}/")
    print(f"  Serving files from: {SERVE_DIR}")
    print(f"  Supports: Yahoo Finance · Multi-category News · Miner API · BTC Hashrate")
    print(f"  Financial data: Financial Modeling Prep (set FMP_API_KEY env var)")
    if ProxyHandler._CARTO_API_KEY:
        _carto_status = f"keyed, via {ProxyHandler._CARTO_API_KEY_SOURCE}"
    else:
        _carto_status = ("no key set — tiles show a watermark. Get one free at "
                          "https://carto.com/basemaps/apikey, then either set CARTO_API_KEY "
                          "or save it to a carto_api_key.txt file next to proxy.py")
    print(f"  Radar basemap: CARTO ({_carto_status})")
    print(f"  Press Ctrl+C to stop")
    print(f"")
    threading.Thread(target=_mempool_mini_warm_loop, daemon=True).start()
    with ThreadingHTTPServer(("127.0.0.1", PORT), ProxyHandler) as httpd:
        httpd.serve_forever()
