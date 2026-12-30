import os
import re
import json
import asyncio
import logging
import zipfile
import io
import itertools
import random
import string
import time
from datetime import datetime
from concurrent.futures import ThreadPoolExecutor

import requests
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import (
    Application,
    CommandHandler,
    MessageHandler,
    CallbackQueryHandler,
    ContextTypes,
    filters,
)

logging.basicConfig(format="%(asctime)s - %(name)s - %(levelname)s - %(message)s", level=logging.INFO)
log = logging.getLogger("spotify-invite-bot")

BOT_TOKEN = os.environ.get("BOT_TOKEN", "")
ALLOWED_USERS = set(int(x) for x in os.environ.get("ALLOWED_USERS", "").split(",") if x.strip().isdigit())
MAX_THREADS = int(os.environ.get("MAX_THREADS", "10"))
PROXY_CHECK_THREADS = int(os.environ.get("PROXY_CHECK_THREADS", "25"))
DEFAULT_PROXY = os.environ.get("DEFAULT_PROXY") or None
MAX_RETRIES = int(os.environ.get("MAX_RETRIES", "3"))

CREDITS = "@uifoe"

SPOTIFY_REQUIRED_COOKIES = {"sp_dc"}
SPOTIFY_COOKIE_NAME_RE = re.compile(r"^[A-Za-z0-9_.\-]{1,80}$")
COOKIE_NOISE_PREFIXES = (
    "email", "plan", "country", "checker", "website", "spotify cookie",
    "spotify cookies", "cookie:", "cookies:", "owner", "free slots",
    "invite link", "address", "next payment", "autopay", "child account",
)

INVITE_URL_RE = re.compile(r"https?://(?:www\.)?spotify\.com/(?:[a-z]{2}/)?family/join/invite/[A-Za-z0-9]+/?")
INVITE_TOKEN_RE = re.compile(r"^[A-Za-z0-9]{16,64}$")

PLAN_NAME_MAP = {
    "duo_premium": "Duo Premium",
    "family_premium_v2": "Family Premium",
    "family_basic": "Family Basic",
    "premium": "Premium",
    "premium_mini": "Premium Mini",
    "basic_premium": "Premium Basic",
    "student_premium": "Student Premium",
    "student_premium_hulu": "Student Premium-Hulu",
    "free": "Free",
}

PREMIUM_PLANS = ("family_premium_v2", "family_basic", "duo_premium")

PLAN_ORDER = [
    "duo_premium", "family_premium_v2", "family_basic", "premium",
    "premium_mini", "basic_premium", "student_premium",
    "student_premium_hulu", "free", "unknown",
]


def plan_name_mapping(plan):
    return PLAN_NAME_MAP.get(plan, "Unknown")


def infer_plan_key(plan_name):
    if not plan_name:
        return "unknown"
    name = plan_name.strip().lower()
    if "free" in name:
        return "free"
    if "family" in name and "basic" in name:
        return "family_basic"
    if "family" in name:
        return "family_premium_v2"
    if "duo" in name:
        return "duo_premium"
    if "student" in name and "hulu" in name:
        return "student_premium_hulu"
    if "student" in name:
        return "student_premium"
    if "mini" in name:
        return "premium_mini"
    if "basic" in name and "premium" in name:
        return "basic_premium"
    if "premium" in name:
        return "premium"
    return "unknown"


def _extract_first(text, patterns, flags=0):
    for pattern in patterns:
        match = re.search(pattern, text, flags)
        if match:
            return match.group(1)
    return None


def _to_int(value):
    try:
        return int(str(value).strip())
    except Exception:
        return None


def parse_next_payment_date_from_html(source):
    normalized = source.replace('\\"', '"').replace("&quot;", '"')
    combined = f"{source}\n{normalized}"
    candidate = _extract_first(
        combined,
        [
            r'next bill[^<]{0,220}?\bon\b\s*([0-9]{1,2}/[0-9]{1,2}/[0-9]{4})',
            r'next payment[^<]{0,220}?\bon\b\s*([0-9]{1,2}/[0-9]{1,2}/[0-9]{4})',
            r'next bill[^<]{0,220}?\bon\b\s*([A-Za-z]{3,9}\s+\d{1,2},\s+\d{4})',
            r'next payment[^<]{0,220}?\bon\b\s*([A-Za-z]{3,9}\s+\d{1,2},\s+\d{4})'
        ],
        flags=re.IGNORECASE
    )
    if not candidate:
        return None
    candidate = candidate.strip()
    for fmt in ("%m/%d/%Y", "%B %d, %Y", "%b %d, %Y"):
        try:
            return datetime.strptime(candidate, fmt).date()
        except Exception:
            pass
    if re.match(r"^\d{1,2}/\d{1,2}/\d{4}$", candidate):
        try:
            part_a, part_b, year = [int(x) for x in candidate.split("/")]
            month, day = part_a, part_b
            if part_a > 12 and part_b <= 12:
                month, day = part_b, part_a
            return datetime(year, month, day).date()
        except Exception:
            return None
    return None


def is_external_billing_managed(source):
    normalized = source.replace('\\"', '"').replace("&quot;", '"')
    combined = f"{source}\n{normalized}"
    return re.search(
        r'managed\s+through\s+(google\s+play|apple|app\s*store|itunes)',
        combined,
        flags=re.IGNORECASE
    ) is not None


def _clean_invite_links(links):
    out = set()
    for l in links:
        if not l:
            continue
        l = l.replace("\\/", "/").strip()
        m = INVITE_URL_RE.search(l)
        if m:
            url = m.group(0)
            if not url.endswith("/"):
                url += "/"
            out.add(url)
    return sorted(out)


def is_real_family_owner(data):
    plan = data.get("currentPlan")
    if plan not in PREMIUM_PLANS:
        return False
    if data.get("isSubAccount") is not False:
        return False
    return True


def enrich_family_data_from_home_api(data, family_json):
    if not isinstance(family_json, dict):
        return data

    members = family_json.get("members")
    if not isinstance(members, list):
        members = []
    access_control = family_json.get("accessControl")
    if not isinstance(access_control, dict):
        access_control = {}
    features = family_json.get("features")
    if not isinstance(features, list):
        features = []

    logged_member = None
    for member in members:
        if isinstance(member, dict) and member.get("isLoggedInUser") is True:
            logged_member = member
            break

    if logged_member is not None:
        is_master = logged_member.get("isMaster")
        if isinstance(is_master, bool):
            data["isSubAccount"] = (not is_master)
        is_child = logged_member.get("isChildAccount")
        if isinstance(is_child, bool):
            data["isChildAccount"] = is_child
        member_country = logged_member.get("country")
        if (not data.get("country") or str(data.get("country")).lower() == "unknown") and member_country:
            data["country"] = str(member_country).upper()

    max_capacity = _to_int(family_json.get("maxCapacity"))
    if max_capacity is not None:
        data["freeSlots"] = max(max_capacity - len(members), 0)
    elif isinstance(access_control.get("planHasFreeSlots"), bool):
        data["freeSlots"] = 1 if access_control.get("planHasFreeSlots") else 0

    family_address = family_json.get("address")
    if family_address:
        data["address"] = str(family_address)

    invite_token = family_json.get("inviteToken")
    if invite_token:
        candidate = f"https://www.spotify.com/family/join/invite/{invite_token}/"
        if INVITE_URL_RE.search(candidate):
            data["inviteLink"] = candidate

    if data.get("currentPlan") in ("unknown", "free"):
        if "kids" in features or "genAlpha" in features:
            data["currentPlan"] = "family_premium_v2"
        else:
            data["currentPlan"] = "family_basic"

    return data


def get_account_data_from_new_api(session, proxy=None):
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
        "Accept": "application/json, text/plain, */*",
        "Referer": "https://open.spotify.com/",
        "Origin": "https://open.spotify.com",
    }

    token = None
    token_urls = [
        "https://open.spotify.com/get_access_token?reason=transport&productType=web_player",
        "https://open.spotify.com/get_access_token?reason=transport&productType=web_player&_authToken=",
    ]
    for u in token_urls:
        try:
            tok = session.get(u, headers=headers, proxies=proxy, timeout=20)
        except Exception:
            continue
        if tok.status_code != 200:
            continue
        try:
            j = tok.json()
        except Exception:
            continue
        if j.get("isAnonymous") is True:
            continue
        token = j.get("accessToken")
        if token:
            break

    if not token:
        return None, 401

    h2 = dict(headers)
    h2["Authorization"] = f"Bearer {token}"
    try:
        me_resp = session.get("https://api.spotify.com/v1/me", headers=h2, proxies=proxy, timeout=20)
    except Exception:
        return None, 0
    if me_resp.status_code != 200:
        return None, me_resp.status_code

    me = me_resp.json()
    data = {
        "loggedIn": True,
        "currentPlan": "unknown",
        "country": (me.get("country") or "unknown").upper(),
        "isRecurring": False,
        "isTrialUser": False,
        "isSubAccount": None,
        "email": me.get("email") or "",
        "inviteLink": "",
        "address": "",
        "freeSlots": None,
        "isChildAccount": False,
        "product": me.get("product") or "unknown",
    }

    plan_name = me.get("product") or ""
    if plan_name:
        data["currentPlan"] = infer_plan_key(plan_name)

    profile_headers = {
        "Accept": "application/json, text/plain, */*",
        "Referer": "https://www.spotify.com/account/profile/",
        "User-Agent": headers["User-Agent"],
    }
    try:
        family_resp = session.get(
            "https://www.spotify.com/api/family/v1/family/home",
            headers=profile_headers, proxies=proxy, timeout=20, allow_redirects=False
        )
        if family_resp.status_code == 200:
            data = enrich_family_data_from_home_api(data, family_resp.json())
    except Exception:
        pass

    try:
        overview_url = "https://www.spotify.com/us/account/overview/?utm_source=spotify&utm_medium=menu&utm_campaign=your_account"
        ov_headers = {
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "User-Agent": headers["User-Agent"],
            "Referer": "https://www.spotify.com/",
        }
        ov = session.get(overview_url, headers=ov_headers, proxies=proxy, timeout=20)
        if ov.status_code == 200:
            m = re.search(r'inviteLink\\":\\"([^"]+)', ov.text)
            if m:
                cand = m.group(1).replace("\\/", "/")
                if INVITE_URL_RE.search(cand):
                    data["inviteLink"] = cand
    except Exception:
        pass

    return data, 200


def extract_invite_links_from_api(session, proxy=None):
    links = set()
    try:
        headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
            "Accept": "application/json, text/plain, */*",
            "Referer": "https://www.spotify.com/",
            "Origin": "https://www.spotify.com",
        }
        tok = session.get(
            "https://open.spotify.com/get_access_token?reason=transport&productType=web_player",
            headers=headers, proxies=proxy, timeout=20
        )
        if tok.status_code != 200:
            return []
        token = tok.json().get("accessToken")
        if not token:
            return []
        h2 = dict(headers)
        h2["Authorization"] = f"Bearer {token}"
        r = session.get("https://api.spotify.com/v1/family/invites", headers=h2, proxies=proxy, timeout=20)
        if r.status_code != 200:
            return []

        def rec(o):
            if isinstance(o, dict):
                for k, v in o.items():
                    if isinstance(v, str) and "invite" in k.lower() and v:
                        m = INVITE_URL_RE.search(v)
                        if m:
                            url = m.group(0)
                            links.add(url if url.endswith("/") else url + "/")
                        elif INVITE_TOKEN_RE.match(v):
                            links.add(f"https://www.spotify.com/family/join/invite/{v}/")
                    rec(v)
            elif isinstance(o, list):
                for i in o:
                    rec(i)
            elif isinstance(o, str):
                for m in re.findall(r"family/join/invite/([A-Za-z0-9]+)", o):
                    links.add(f"https://www.spotify.com/family/join/invite/{m}/")

        rec(r.json())
    except Exception:
        pass
    return sorted(links)


def _looks_like_cookie_name(k):
    if not k:
        return False
    if " " in k or ":" in k or "\t" in k:
        return False
    return bool(SPOTIFY_COOKIE_NAME_RE.match(k))


def _is_spotify_domain(d):
    if not d:
        return True
    d = d.strip().lower().lstrip(".")
    return "spotify" in d


def _is_noise_key(k):
    lk = k.lower().strip()
    for p in COOKIE_NOISE_PREFIXES:
        if lk.startswith(p):
            return True
    return False


def _add_cookie(raw, k, v):
    if not k or not v:
        return
    k = k.strip()
    v = v.strip()
    if not _looks_like_cookie_name(k):
        return
    if _is_noise_key(k):
        return
    raw[k] = v


def _parse_netscape_line(line):
    if line.startswith("#HttpOnly_"):
        line = line[len("#HttpOnly_"):]
    parts = line.split("\t")
    if len(parts) < 7:
        return None
    domain, flag, path, secure, expiry, name, value = parts[:7]
    if not _is_spotify_domain(domain):
        return None
    if not name.strip() or not value.strip():
        return None
    return name.strip(), value.strip()


def _parse_short_tab(line):
    parts = line.split("\t")
    if len(parts) == 3:
        d, n, v = parts
        if _is_spotify_domain(d) or d.strip() in ("", "-", "*"):
            if n.strip() and v.strip():
                return n.strip(), v.strip()
    if len(parts) == 2:
        n, v = parts
        if n.strip() and v.strip():
            return n.strip(), v.strip()
    return None


def _parse_cookie_header_line(line):
    s = line.strip()
    for pref in ("cookie:", "cookies:", "spotify cookie:", "spotify cookies:", "spotify cookie :"):
        if s.lower().startswith(pref):
            s = s[len(pref):].strip()
            break
    s = s.replace("👇", "").strip()
    out = []
    if "=" not in s:
        return out
    for part in s.split(";"):
        if "=" in part:
            k, v = part.split("=", 1)
            out.append((k.strip(), v.strip()))
    return out


def _try_json_cookies(text):
    t = text.strip()
    if not t or t[0] not in "{[":
        return None
    try:
        obj = json.loads(t)
    except Exception:
        return None
    raw = {}

    def collect(o):
        if isinstance(o, dict):
            if "name" in o and "value" in o and isinstance(o["name"], str) and isinstance(o["value"], str):
                dom = o.get("domain") or o.get("host") or o.get("url") or ""
                if _is_spotify_domain(dom):
                    _add_cookie(raw, o["name"], o["value"])
                return
            for k, v in o.items():
                if isinstance(v, str):
                    _add_cookie(raw, k, v)
                elif isinstance(v, (dict, list)):
                    collect(v)
            return
        if isinstance(o, list):
            for i in o:
                collect(i)

    collect(obj)
    return list(raw.items()) if raw else None


def parse_cookies_from_text(text):
    j = _try_json_cookies(text)
    if j:
        return j

    raw = {}
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("#HttpOnly_"):
            s = s[len("#HttpOnly_"):]
        if s.startswith("#"):
            continue

        low = s.lower()
        if low.startswith((
            "plan:", "email:", "country:", "checker by", "website:", "owner:",
            "free slots:", "invite link:", "address:", "next payment:",
            "autopay:", "child account:",
        )):
            if "=" in s and ";" in s:
                for k, v in _parse_cookie_header_line(s):
                    _add_cookie(raw, k, v)
            continue

        ns = _parse_netscape_line(s)
        if ns:
            _add_cookie(raw, *ns)
            continue

        st = _parse_short_tab(s)
        if st:
            _add_cookie(raw, *st)
            continue

        if "=" in s and (";" in s or "cookie" in low):
            for k, v in _parse_cookie_header_line(s):
                _add_cookie(raw, k, v)
            continue

        if "=" in s:
            k, v = s.split("=", 1)
            _add_cookie(raw, k, v)
            continue

    return list(raw.items())


def has_spotify_session(cookies):
    return bool({k for k, _ in cookies} & SPOTIFY_REQUIRED_COOKIES)


def extract_email_hint(text):
    m = re.search(r"Email:[ \t]*([^\s]+)", text)
    if m:
        e = m.group(1).strip()
        if e and "@" in e and not e.startswith(":"):
            return e
    return None


def parse_proxy_line(line):
    s = line.strip()
    if not s or s.startswith("#"):
        return None
    s = re.sub(r'^([a-zA-Z][a-zA-Z0-9+.-]*):/+', r'\1://', s)
    s = re.sub(r'\s+', ' ', s).strip()
    url_like = re.match(
        r'^(?P<scheme>https?|socks5h?|socks4a?)://'
        r'(?:(?P<user>[^:@\s]+):(?P<password>[^@\s]+)@)?'
        r'(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+)$',
        s, flags=re.IGNORECASE
    )
    if url_like:
        d = url_like.groupdict()
        scheme = d["scheme"].lower()
        if d.get("user") and d.get("password"):
            return f"{scheme}://{d['user']}:{d['password']}@{d['host']}:{d['port']}"
        return f"{scheme}://{d['host']}:{d['port']}"
    up_hp = re.match(r'^(?P<user>[^:@\s]+):(?P<password>[^@\s]+)@(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+)$', s)
    if up_hp:
        d = up_hp.groupdict()
        return f"http://{d['user']}:{d['password']}@{d['host']}:{d['port']}"
    hp_up = re.match(r'^(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+)@(?P<user>[^:@\s]+):(?P<password>[^@\s]+)$', s)
    if hp_up:
        d = hp_up.groupdict()
        return f"http://{d['user']}:{d['password']}@{d['host']}:{d['port']}"
    hp = re.match(r'^(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+)$', s)
    if hp:
        d = hp.groupdict()
        return f"http://{d['host']}:{d['port']}"
    four = s.split(':')
    if len(four) == 4:
        a, b, c, d = four
        if b.isdigit() and not d.isdigit():
            return f"http://{c}:{d}@{a}:{b}"
        if d.isdigit() and not b.isdigit():
            return f"http://{a}:{b}@{c}:{d}"
    for pattern in [
        r'^(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+)\s+(?P<user>[^:\s]+):(?P<password>\S+)$',
        r'^(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+)\|(?P<user>[^:\s]+):(?P<password>\S+)$',
        r'^(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+);(?P<user>[^:\s]+):(?P<password>\S+)$',
        r'^(?P<host>\[[^\]]+\]|[^:\s]+):(?P<port>\d+),(?P<user>[^:\s]+):(?P<password>\S+)$'
    ]:
        m = re.match(pattern, s)
        if m:
            d = m.groupdict()
            return f"http://{d['user']}:{d['password']}@{d['host']}:{d['port']}"
    return None


def parse_proxies_from_text(text):
    out = []
    for line in text.splitlines():
        p = parse_proxy_line(line)
        if p:
            out.append(p)
    return out


def check_proxy(proxy):
    try:
        r = requests.get(
            "http://api.ipify.org",
            proxies={"http": proxy, "https": proxy},
            timeout=8,
        )
        return proxy if r.status_code == 200 else None
    except Exception:
        return None


def _session_for(cookies):
    s = requests.Session()
    for k, v in cookies:
        s.cookies.set(k, v, domain=".spotify.com", path="/")
    s.headers.update({
        "Accept-Encoding": "identity",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
    })
    return s


def process_one(filename, cookies, email_hint=None, proxy=None, all_proxies=None, max_retries=MAX_RETRIES):
    out = {
        "file": filename,
        "valid": False,
        "email": None,
        "country": None,
        "plan": None,
        "plan_name": None,
        "owner": None,
        "free_slots": None,
        "invite_links": [],
        "address": None,
        "next_payment": None,
        "autopay": None,
        "child": None,
        "error": None,
    }

    candidates = []
    if proxy:
        candidates.append(proxy)
    if all_proxies:
        random.shuffle(all_proxies)
        for p in all_proxies:
            if p not in candidates:
                candidates.append(p)
    if not candidates:
        candidates = [None]
    candidates = candidates[:max_retries]

    last_error = None
    for attempt, pd in enumerate(candidates):
        try:
            session = _session_for(cookies)
            data, status = get_account_data_from_new_api(session, pd)
            if status == 200 and data:
                out["valid"] = True
                out["email"] = data.get("email") or email_hint or ""
                out["country"] = data.get("country") or "unknown"
                out["plan"] = data.get("currentPlan") or "unknown"
                out["plan_name"] = plan_name_mapping(out["plan"])
                out["owner"] = "True" if data.get("isSubAccount") is False else "False"
                out["free_slots"] = data.get("freeSlots")
                out["address"] = data.get("address") or None
                out["next_payment"] = data.get("nextPaymentDate") or None
                out["autopay"] = data.get("autopayStatus") or None
                out["child"] = "True" if data.get("isChildAccount") else None

                links = set()
                if is_real_family_owner(data):
                    if data.get("inviteLink"):
                        links.add(data["inviteLink"])
                    links.update(extract_invite_links_from_api(session, pd))
                out["invite_links"] = _clean_invite_links(links)
                return out

            last_error = f"status_{status}"
            if attempt < len(candidates) - 1:
                continue
            break
        except Exception as e:
            last_error = str(e)[:120]
            if attempt < len(candidates) - 1:
                continue

    out["error"] = last_error or "unknown"
    if email_hint:
        out["email"] = email_hint
    return out


def extract_zip(zip_bytes):
    entries = []
    skipped = 0
    with zipfile.ZipFile(io.BytesIO(zip_bytes)) as zf:
        for name in zf.namelist():
            if name.endswith("/") or not name.lower().endswith(".txt"):
                continue
            try:
                text = zf.read(name).decode("utf-8", errors="ignore")
            except Exception:
                continue
            cookies = parse_cookies_from_text(text)
            if not cookies or not has_spotify_session(cookies):
                skipped += 1
                continue
            entries.append((name, cookies, extract_email_hint(text)))
    return entries, skipped


def is_allowed(update):
    if not ALLOWED_USERS:
        return True
    return update.effective_user and update.effective_user.id in ALLOWED_USERS


def progress_bar(done, total, width=24):
    if total <= 0:
        return "[" + ("=" * width) + "] 100%"
    ratio = min(max(done / total, 0), 1)
    filled = int(ratio * width)
    bar = "=" * filled + "-" * (width - filled)
    return f"[{bar}] {int(ratio * 100)}% ({done}/{total})"


def build_summary_text(results, valid, invalid, groups, live_proxies):
    premium_count = sum(len(v) for v in groups.values())
    lines = [
        f"Credits: {CREDITS}",
        f"Total: {len(results)} | Valid: {len(valid)} | Invalid: {len(invalid)} | Premium+links: {premium_count}",
    ]
    if live_proxies:
        lines.append(f"Live proxies rotating: {len(live_proxies)}")
    lines.append("")
    for plan in PLAN_ORDER:
        if plan not in groups:
            continue
        items = groups[plan]
        pname = plan_name_mapping(plan)
        lines.append(f"=== {pname.upper()} ({len(items)}) ===")
        for r in items:
            email = r["email"] or "?"
            country = r["country"] or "?"
            slots = r.get("free_slots")
            slots_tag = f" slots={slots}" if slots is not None else ""
            lines.append(f"✓ {email} [{country}]{slots_tag} -> {len(r['invite_links'])} link(s)")
            for l in r["invite_links"]:
                lines.append(f"   {l}")
            if r.get("address"):
                lines.append(f"   address: {r['address']}")
            if r.get("next_payment"):
                lines.append(f"   next_payment: {r['next_payment']}")
        lines.append("")
    if invalid:
        lines.append(f"=== INVALID ({len(invalid)}) ===")
        for r in invalid:
            lines.append(f"✗ {r.get('email') or r['file']} -> {r['error']}")
    return "\n".join(lines)


async def cmd_start(update, context):
    if not is_allowed(update):
        return
    await update.message.reply_text(
        "Spotify Premium Family Invite Puller\n"
        f"Bot by: {CREDITS}\n\n"
        "Only premium owners (Family Premium / Family Basic / Duo Premium) with real invite links are reported.\n"
        "Free accounts and non-owner accounts are ignored.\n\n"
        "Send cookies as .zip (nested .txt) / .txt / .json / text.\n"
        "Proxies: /setproxies (bulk .txt, auto-validated, rotated + retried per cookie).\n\n"
        "Commands:\n"
        "/start - help\n"
        "/run - process queued\n"
        "/setproxies - upload proxy .txt\n"
        "/checkproxies - re-validate proxies\n"
        "/proxystatus - proxy count\n"
        "/clearproxies - remove proxies\n"
        "/status - queue + proxies\n"
        "/cancel - clear queue\n\n"
        f"Credits: {CREDITS}"
    )


async def cmd_setproxies(update, context):
    if not is_allowed(update):
        return
    context.user_data["awaiting_proxies"] = True
    await update.message.reply_text("Send a .txt file with proxies, one per line.")


async def cmd_checkproxies(update, context):
    if not is_allowed(update):
        return
    proxies = context.user_data.get("proxies_all") or []
    if not proxies:
        await update.message.reply_text("No proxies set.")
        return
    msg = await update.message.reply_text(f"Checking {len(proxies)} proxies...\n{progress_bar(0, len(proxies))}")
    loop = asyncio.get_event_loop()
    live = []
    done = 0
    last_edit = 0.0
    with ThreadPoolExecutor(max_workers=PROXY_CHECK_THREADS) as ex:
        futs = [loop.run_in_executor(ex, check_proxy, p) for p in proxies]
        for f in asyncio.as_completed(futs):
            r = await f
            done += 1
            if r:
                live.append(r)
            now = time.time()
            if now - last_edit >= 2.0 or done == len(proxies):
                last_edit = now
                try:
                    await msg.edit_text(f"Checking proxies...\n{progress_bar(done, len(proxies))}\nLive: {len(live)}")
                except Exception:
                    pass
    context.user_data["proxies"] = live
    await msg.edit_text(f"Live: {len(live)}/{len(proxies)}")


async def cmd_proxystatus(update, context):
    if not is_allowed(update):
        return
    live = len(context.user_data.get("proxies") or [])
    all_p = len(context.user_data.get("proxies_all") or [])
    await update.message.reply_text(f"Proxies: {live} live / {all_p} total")


async def cmd_clearproxies(update, context):
    if not is_allowed(update):
        return
    context.user_data.pop("proxies", None)
    context.user_data.pop("proxies_all", None)
    await update.message.reply_text("Proxies cleared.")


async def cmd_status(update, context):
    if not is_allowed(update):
        return
    q = len(context.user_data.get("queue", []))
    live = len(context.user_data.get("proxies") or [])
    await update.message.reply_text(f"Queued: {q}\nLive proxies: {live}")


async def cmd_cancel(update, context):
    if not is_allowed(update):
        return
    context.user_data.pop("queue", None)
    await update.message.reply_text("Cleared.")


async def cmd_run(update, context):
    if not is_allowed(update):
        return
    queue = context.user_data.pop("queue", None)
    if not queue:
        await update.message.reply_text("Nothing queued.")
        return
    await run_queue(update, context, queue)


async def run_queue(update, context, queue):
    live_proxies = context.user_data.get("proxies") or []
    if live_proxies:
        cyc = itertools.cycle(live_proxies)
        assignments = [next(cyc) for _ in queue]
    else:
        assignments = [DEFAULT_PROXY] * len(queue)

    msg = await update.effective_message.reply_text(
        f"Starting...\n{progress_bar(0, len(queue))}\nproxies: {len(live_proxies) or 'none'} | threads: {MAX_THREADS} | retries: {MAX_RETRIES}"
    )
    loop = asyncio.get_event_loop()
    results = []
    done = 0
    last_edit = 0.0
    with ThreadPoolExecutor(max_workers=MAX_THREADS) as ex:
        futs = []
        for (f, c, e), proxy in zip(queue, assignments):
            pd = {"http": proxy, "https": proxy} if proxy else None
            all_pd = [{"http": p, "https": p} for p in live_proxies] if live_proxies else None
            futs.append(loop.run_in_executor(ex, process_one, f, c, e, pd, all_pd, MAX_RETRIES))
        for f in asyncio.as_completed(futs):
            r = await f
            results.append(r)
            done += 1
            now = time.time()
            if now - last_edit >= 2.0 or done == len(queue):
                last_edit = now
                try:
                    await msg.edit_text(
                        f"Processing...\n{progress_bar(done, len(queue))}\n"
                        f"valid: {sum(1 for x in results if x['valid'])} | invalid: {sum(1 for x in results if not x['valid'])}"
                    )
                except Exception:
                    pass

    valid = [r for r in results if r["valid"]]
    invalid = [r for r in results if not r["valid"]]

    groups = {}
    for r in valid:
        plan = r.get("plan") or "unknown"
        if plan not in PREMIUM_PLANS:
            continue
        if not r.get("invite_links"):
            continue
        if r.get("owner") != "True":
            continue
        groups.setdefault(plan, []).append(r)

    summary = build_summary_text(results, valid, invalid, groups, live_proxies)
    try:
        await msg.edit_text(summary if len(summary) <= 3500 else summary[:3500] + "\n...truncated")
    except Exception:
        pass

    buf = summary.encode()
    await update.effective_message.reply_document(
        document=buf,
        filename="summary.txt",
        caption=f"Summary | Premium+links: {sum(len(v) for v in groups.values())} | Credits: {CREDITS}",
    )

    for plan, items in groups.items():
        links_all = sorted(set(l for r in items for l in r["invite_links"]))
        if links_all:
            buf = "\n".join(links_all).encode()
            await update.effective_message.reply_document(
                document=buf,
                filename=f"links_{plan}.txt",
                caption=f"{plan_name_mapping(plan)}: {len(links_all)} unique link(s) from {len(items)} account(s)\nCredits: {CREDITS}",
            )

    all_links = sorted(set(l for r in valid for l in r["invite_links"]))
    if all_links:
        buf = "\n".join(all_links).encode()
        await update.effective_message.reply_document(
            document=buf,
            filename="links_all.txt",
            caption=f"All premium: {len(all_links)} unique link(s)\nCredits: {CREDITS}",
        )

    owner_blocks = []
    for plan, items in groups.items():
        for r in items:
            owner_blocks.append(f"Plan: {r['plan_name']}")
            owner_blocks.append(f"Email: {r['email']}")
            owner_blocks.append(f"Country: {r['country']}")
            if r.get("free_slots") is not None:
                owner_blocks.append(f"Free Slots: {r['free_slots']}")
            for l in r["invite_links"]:
                owner_blocks.append(f"Invite: {l}")
            if r.get("address"):
                owner_blocks.append(f"Address: {r['address']}")
            if r.get("next_payment"):
                owner_blocks.append(f"Next Payment: {r['next_payment']}")
            owner_blocks.append("")
    if owner_blocks:
        buf = "\n".join(owner_blocks).encode()
        await update.effective_message.reply_document(
            document=buf,
            filename="premium_owners.txt",
            caption=f"Premium owners with invites: {sum(len(v) for v in groups.values())} | Credits: {CREDITS}",
        )


async def on_document(update, context):
    if not is_allowed(update):
        return
    doc = update.message.document
    name = doc.file_name.lower()
    file = await doc.get_file()
    raw = bytes(await file.download_as_bytearray())

    if context.user_data.pop("awaiting_proxies", False):
        if not name.endswith(".txt"):
            await update.message.reply_text("Send a .txt file with proxies.")
            return
        text = raw.decode("utf-8", errors="ignore")
        proxies = parse_proxies_from_text(text)
        if not proxies:
            await update.message.reply_text("No valid proxies found.")
            return
        context.user_data["proxies_all"] = proxies
        msg = await update.message.reply_text(f"Parsed {len(proxies)} proxies. Checking live...\n{progress_bar(0, len(proxies))}")
        loop = asyncio.get_event_loop()
        live = []
        done = 0
        last_edit = 0.0
        with ThreadPoolExecutor(max_workers=PROXY_CHECK_THREADS) as ex:
            futs = [loop.run_in_executor(ex, check_proxy, p) for p in proxies]
            for f in asyncio.as_completed(futs):
                r = await f
                done += 1
                if r:
                    live.append(r)
                now = time.time()
                if now - last_edit >= 2.0 or done == len(proxies):
                    last_edit = now
                    try:
                        await msg.edit_text(
                            f"Checking proxies...\n{progress_bar(done, len(proxies))}\nLive: {len(live)}"
                        )
                    except Exception:
                        pass
        context.user_data["proxies"] = live
        await msg.edit_text(f"Proxies loaded: {len(live)} live / {len(proxies)} total")
        return

    if name.endswith(".zip"):
        try:
            entries, skipped = extract_zip(raw)
        except Exception as e:
            await update.message.reply_text(f"Failed zip: {e}")
            return
        if not entries:
            await update.message.reply_text(f"No valid Spotify cookies found in zip. Skipped: {skipped}")
            return
        context.user_data["queue"] = entries
        kb = InlineKeyboardMarkup([[InlineKeyboardButton(f"Run {len(entries)} account(s)", callback_data="run")]])
        await update.message.reply_text(
            f"Found {len(entries)} valid account(s). Skipped: {skipped}. Press Run or /run.",
            reply_markup=kb,
        )
        return

    if name.endswith(".txt"):
        text = raw.decode("utf-8", errors="ignore")
        cookies = parse_cookies_from_text(text)
        if not cookies or not has_spotify_session(cookies):
            await update.message.reply_text("No valid Spotify cookies in txt (missing sp_dc).")
            return
        entries = [(doc.file_name, cookies, extract_email_hint(text))]
        context.user_data["queue"] = entries
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("Run 1 account", callback_data="run")]])
        await update.message.reply_text("Loaded 1 valid account. Press Run or /run.", reply_markup=kb)
        return

    if name.endswith(".json"):
        text = raw.decode("utf-8", errors="ignore")
        cookies = parse_cookies_from_text(text)
        if not cookies or not has_spotify_session(cookies):
            await update.message.reply_text("No valid Spotify cookies in json (missing sp_dc).")
            return
        entries = [(doc.file_name, cookies, None)]
        context.user_data["queue"] = entries
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("Run 1 account", callback_data="run")]])
        await update.message.reply_text("Loaded 1 valid account from JSON. Press Run or /run.", reply_markup=kb)
        return

    await update.message.reply_text("Send .zip / .txt / .json.")


async def on_text(update, context):
    if not is_allowed(update):
        return
    text = update.message.text or ""
    cookies = parse_cookies_from_text(text)
    if not cookies or not has_spotify_session(cookies):
        await update.message.reply_text("No valid Spotify cookies found (missing sp_dc).")
        return
    entries = [("text", cookies, extract_email_hint(text))]
    context.user_data["queue"] = entries
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("Run 1 account", callback_data="run")]])
    await update.message.reply_text("Queued 1 valid account. Press Run or /run.", reply_markup=kb)


async def on_callback(update, context):
    if not is_allowed(update):
        return
    q = update.callback_query
    await q.answer()
    if q.data == "run":
        await cmd_run(update, context)


def main():
    if not BOT_TOKEN:
        print("BOT_TOKEN required")
        return
    app = Application.builder().token(BOT_TOKEN).build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("run", cmd_run))
    app.add_handler(CommandHandler("setproxies", cmd_setproxies))
    app.add_handler(CommandHandler("checkproxies", cmd_checkproxies))
    app.add_handler(CommandHandler("proxystatus", cmd_proxystatus))
    app.add_handler(CommandHandler("clearproxies", cmd_clearproxies))
    app.add_handler(CommandHandler("status", cmd_status))
    app.add_handler(CommandHandler("cancel", cmd_cancel))
    app.add_handler(CallbackQueryHandler(on_callback))
    app.add_handler(MessageHandler(filters.Document.ALL, on_document))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    print(f"[*] Bot starting... | Credits: {CREDITS}")
    app.run_polling(allowed_updates=Update.ALL_TYPES)


if __name__ == "__main__":
    main()
