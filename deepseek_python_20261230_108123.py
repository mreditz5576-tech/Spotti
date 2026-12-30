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

CREDITS = "@uifoe"

SPOTIFY_REQUIRED_COOKIES = {"sp_dc"}
SPOTIFY_COOKIE_NAME_RE = re.compile(r"^[A-Za-z0-9_.\-]{1,80}$")
COOKIE_NOISE_PREFIXES = ("email", "plan", "country", "checker", "website", "spotify cookie", "spotify cookies", "cookie:", "cookies:", "owner", "free slots", "invite link", "address", "next payment", "autopay", "child account")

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


def parse_overview_data(source):
    normalized = source.replace('\\"', '"').replace("&quot;", '"')
    combined = f"{source}\n{normalized}"

    logged_in = (
        ('loggedIn\\":true' in source) or
        ('"loggedIn":true' in normalized) or
        ('"isLoggedInUser":true' in normalized)
    )

    plan_name = _extract_first(
        combined,
        [
            r'planName\\":\\"([^"]+)',
            r'"planName":"([^"]+)"',
            r'data-encore-id="text">([^<]+)<'
        ],
        flags=re.IGNORECASE
    )
    plan_key = infer_plan_key(plan_name or "")

    country = _extract_first(
        combined,
        [
            r'country\\":\\"([A-Za-z]{2})',
            r'"country":"([A-Za-z]{2})"',
            r'countryCode\\":\\"([A-Za-z]{2})',
            r'"countryCode":"([A-Za-z]{2})"'
        ]
    )
    if country:
        country = country.upper()

    is_master_match = _extract_first(
        combined,
        [r'isMaster\\":(true|false)', r'"isMaster":(true|false)'],
        flags=re.IGNORECASE
    )
    is_sub_account_match = _extract_first(
        combined,
        [r'isSubAccount\\":(true|false)', r'"isSubAccount":(true|false)'],
        flags=re.IGNORECASE
    )
    is_child_account_match = _extract_first(
        combined,
        [r'isChildAccount\\":(true|false)', r'"isChildAccount":(true|false)'],
        flags=re.IGNORECASE
    )
    recurring_match = _extract_first(
        combined,
        [r'isRecurring\\":(true|false)', r'"isRecurring":(true|false)'],
        flags=re.IGNORECASE
    )
    trial_match = _extract_first(
        combined,
        [r'isTrialUser\\":(true|false)', r'"isTrialUser":(true|false)'],
        flags=re.IGNORECASE
    )
    email = _extract_first(
        combined,
        [r'email\\":\\"([^"]+)', r'"email":"([^"]+)"'],
        flags=re.IGNORECASE
    )
    invite_link = _extract_first(
        combined,
        [
            r'inviteLink\\":\\"([^"]+)',
            r'"inviteLink":"([^"]+)"',
            r'(https://www\.spotify\.com/[^"\s]*family[^"\s]*)'
        ],
        flags=re.IGNORECASE
    )
    address = _extract_first(
        combined,
        [
            r'address\\":\\"([^"]+)',
            r'"address":"([^"]+)"',
            r'streetAddress\\":\\"([^"]+)',
            r'"streetAddress":"([^"]+)"'
        ],
        flags=re.IGNORECASE
    )
    free_slots_direct = _extract_first(
        combined,
        [
            r'freeSlots\\":(\d+)',
            r'"freeSlots":(\d+)',
            r'availableSlots\\":(\d+)',
            r'"availableSlots":(\d+)'
        ],
        flags=re.IGNORECASE
    )
    members_count = _extract_first(
        combined,
        [
            r'membersCount\\":(\d+)',
            r'"membersCount":(\d+)',
            r'memberCount\\":(\d+)',
            r'"memberCount":(\d+)'
        ],
        flags=re.IGNORECASE
    )
    max_members = _extract_first(
        combined,
        [
            r'maxMembers\\":(\d+)',
            r'"maxMembers":(\d+)',
            r'memberLimit\\":(\d+)',
            r'"memberLimit":(\d+)'
        ],
        flags=re.IGNORECASE
    )

    is_sub_account = None
    if is_master_match is not None:
        is_sub_account = (is_master_match.lower() != "true")
    elif is_sub_account_match is not None:
        is_sub_account = (is_sub_account_match.lower() == "true")

    free_slots = _to_int(free_slots_direct)
    if free_slots is None:
        members_count_int = _to_int(members_count)
        max_members_int = _to_int(max_members)
        if members_count_int is not None and max_members_int is not None:
            free_slots = max(max_members_int - members_count_int, 0)

    if invite_link:
        invite_link = invite_link.replace("\\/", "/")

    return {
        "loggedIn": logged_in,
        "currentPlan": plan_key,
        "country": country or "unknown",
        "isRecurring": recurring_match is not None and recurring_match.lower() == "true",
        "isTrialUser": trial_match is not None and trial_match.lower() == "true",
        "isSubAccount": is_sub_account,
        "email": email or "",
        "inviteLink": invite_link or "",
        "address": address or "",
        "freeSlots": free_slots,
        "isChildAccount": is_child_account_match is not None and is_child_account_match.lower() == "true"
    }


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
        data["inviteLink"] = f"https://www.spotify.com/family/join/invite/{invite_token}/"

    if data.get("currentPlan") in ("unknown", "free"):
        if "kids" in features or "genAlpha" in features:
            data["currentPlan"] = "family_premium_v2"
        else:
            data["currentPlan"] = "family_basic"

    return data


def get_account_data_from_new_api(session, proxy=None):
    overview_headers = {
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.5",
        "Cache-Control": "no-cache",
        "Connection": "keep-alive",
        "Pragma": "no-cache",
        "Upgrade-Insecure-Requests": "1",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:132.0) Gecko/20100101 Firefox/132.0",
        "X-Requested-With": "XMLHttpRequest"
    }
    overview_urls = [
        "https://www.spotify.com/us/account/overview/?utm_source=spotify&utm_medium=menu&utm_campaign=your_account",
        "https://www.spotify.com/account/overview/?utm_source=spotify&utm_medium=menu&utm_campaign=your_account"
    ]
    overview_resp = None
    last_status_code = None
    for overview_url in overview_urls:
        try:
            resp = session.get(overview_url, headers=overview_headers, proxies=proxy, timeout=20)
        except Exception:
            last_status_code = 0
            continue
        last_status_code = resp.status_code
        if resp.status_code in (403, 429):
            return None, resp.status_code
        if resp.status_code == 200:
            overview_resp = resp
            break

    if overview_resp is None:
        return None, last_status_code if last_status_code is not None else 500

    data = parse_overview_data(overview_resp.text)
    if not data.get("loggedIn"):
        return None, 401

    profile_headers = {
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "en-US,en;q=0.5",
        "Cache-Control": "no-cache",
        "Connection": "keep-alive",
        "Pragma": "no-cache",
        "Referer": "https://www.spotify.com/account/profile/",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:132.0) Gecko/20100101 Firefox/132.0"
    }
    try:
        profile_resp = session.get(
            "https://www.spotify.com/api/account-settings/v1/profile",
            headers=profile_headers,
            proxies=proxy,
            timeout=20,
            allow_redirects=False
        )
        if profile_resp.status_code == 200:
            try:
                profile_json = profile_resp.json()
                profile_section = profile_json.get("profile", {})
                if not isinstance(profile_section, dict):
                    profile_section = {}
                profile_country = profile_section.get("country") or profile_json.get("country")
                profile_email = profile_section.get("email") or profile_json.get("email")
                if profile_country:
                    data["country"] = str(profile_country).upper()
                if profile_email:
                    data["email"] = str(profile_email)
            except Exception:
                pass
    except Exception:
        pass

    try:
        family_resp = session.get(
            "https://www.spotify.com/api/family/v1/family/home",
            headers=profile_headers,
            proxies=proxy,
            timeout=20,
            allow_redirects=False
        )
        if family_resp.status_code == 200:
            try:
                family_json = family_resp.json()
                data = enrich_family_data_from_home_api(data, family_json)
            except Exception:
                pass
    except Exception:
        pass

    manage_url_candidates = [
        "https://www.spotify.com/us/account/subscription/manage/",
        "https://www.spotify.com/account/subscription/manage/"
    ]
    for manage_url in manage_url_candidates:
        try:
            manage_resp = session.get(
                manage_url,
                headers=overview_headers,
                proxies=proxy,
                timeout=20,
                allow_redirects=True
            )
            if manage_resp.status_code == 200 and manage_resp.text:
                if is_external_billing_managed(manage_resp.text):
                    data["autopayStatus"] = "Unknown"
                    data.pop("nextPaymentDate", None)
                    break
                next_payment_date = parse_next_payment_date_from_html(manage_resp.text)
                if next_payment_date is not None:
                    data["isRecurring"] = True
                    data["nextPaymentDate"] = next_payment_date.isoformat()
                    data["autopayStatus"] = "True"
                    break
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
                    if isinstance(v, str) and re.match(r"^[a-f0-9]{16,64}$", v):
                        links.add(f"https://www.spotify.com/family/join/invite/{v}/")
                    elif "invite" in k.lower() and isinstance(v, str) and v:
                        if v.startswith("http"):
                            links.add(v)
                        else:
                            links.add(f"https://www.spotify.com/family/join/invite/{v}/")
                    rec(v)
            elif isinstance(o, list):
                for i in o:
                    rec(i)
            elif isinstance(o, str):
                for m in re.findall(r"invite/([a-zA-Z0-9]+)", o):
                    links.add(f"https://www.spotify.com/family/join/invite/{m}/")
                for m in re.findall(r"inviteToken[\"']?\s*[:=]\s*[\"']([^\"']+)", o):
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
        if low.startswith(("plan:", "email:", "country:", "checker by", "website:", "owner:", "free slots:", "invite link:", "address:", "next payment:", "autopay:", "child account:")):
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


def process_one(filename, cookies, email_hint=None, proxy=None):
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
    try:
        session = requests.Session()
        session.cookies.update(dict(cookies))
        session.headers.update({"Accept-Encoding": "identity"})

        data, status = get_account_data_from_new_api(session, proxy)
        if status != 200 or not data:
            out["error"] = f"status_{status}"
            if email_hint:
                out["email"] = email_hint
            return out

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
        if data.get("inviteLink"):
            links.add(data["inviteLink"])
        extra = extract_invite_links_from_api(session, proxy)
        links.update(extra)
        out["invite_links"] = sorted(links)
    except Exception as e:
        out["error"] = str(e)[:120]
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


async def cmd_start(update, context):
    if not is_allowed(update):
        return
    await update.message.reply_text(
        "Spotify Checker + Invite Extractor Bot\n"
        f"Bot by: {CREDITS}\n\n"
        "Send cookies as .zip (nested .txt) / .txt / .json / text.\n"
        "Proxies: /setproxies (bulk .txt, auto-validated, rotated per cookie).\n\n"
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
    msg = await update.message.reply_text(f"Checking {len(proxies)} proxies...")
    loop = asyncio.get_event_loop()
    live = []
    with ThreadPoolExecutor(max_workers=PROXY_CHECK_THREADS) as ex:
        futs = [loop.run_in_executor(ex, check_proxy, p) for p in proxies]
        for f in asyncio.as_completed(futs):
            r = await f
            if r:
                live.append(r)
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
        f"Processing {len(queue)} account(s) | proxies: {len(live_proxies) or 'none'} | threads: {MAX_THREADS}"
    )
    loop = asyncio.get_event_loop()
    results = []
    with ThreadPoolExecutor(max_workers=MAX_THREADS) as ex:
        futs = []
        for (f, c, e), proxy in zip(queue, assignments):
            pd = {"http": proxy, "https": proxy} if proxy else None
            futs.append(loop.run_in_executor(ex, process_one, f, c, e, pd))
        for f in asyncio.as_completed(futs):
            results.append(await f)

    valid = [r for r in results if r["valid"]]
    invalid = [r for r in results if not r["valid"]]

    groups = {}
    for r in valid:
        plan = r.get("plan") or "unknown"
        groups.setdefault(plan, []).append(r)

    lines = [
        f"Credits: {CREDITS}",
        f"Total: {len(results)} | Valid: {len(valid)} | Invalid: {len(invalid)}",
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
            owner = r.get("owner")
            slots = r.get("free_slots")
            owner_tag = ""
            if plan in ("duo_premium", "family_premium_v2", "family_basic") and owner is not None:
                owner_tag = f" owner={owner}"
            slots_tag = ""
            if slots is not None and plan in ("family_premium_v2", "family_basic"):
                slots_tag = f" slots={slots}"
            lines.append(f"✓ {email} [{country}]{owner_tag}{slots_tag} -> {len(r['invite_links'])} link(s)")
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

    body = "\n".join(lines)
    if len(body) > 3500:
        body = body[:3500] + "\n...truncated"
    await msg.edit_text(body)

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
            caption=f"All plans: {len(all_links)} unique link(s)\nCredits: {CREDITS}",
        )

    owner_only = [r for r in valid if r.get("owner") == "True" and r.get("invite_links") and r.get("plan") in ("family_premium_v2", "family_basic")]
    if owner_only:
        with_address = []
        for r in owner_only:
            with_address.append(f"Email: {r['email']}")
            with_address.append(f"Country: {r['country']}")
            with_address.append(f"Plan: {r['plan_name']}")
            if r.get("free_slots") is not None:
                with_address.append(f"Free Slots: {r['free_slots']}")
            for l in r["invite_links"]:
                with_address.append(f"Invite: {l}")
            if r.get("address"):
                with_address.append(f"Address: {r['address']}")
            if r.get("next_payment"):
                with_address.append(f"Next Payment: {r['next_payment']}")
            with_address.append("")
        buf = "\n".join(with_address).encode()
        await update.effective_message.reply_document(
            document=buf,
            filename="family_owner_invites.txt",
            caption=f"Family owners with invites: {len(owner_only)}\nCredits: {CREDITS}",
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
        msg = await update.message.reply_text(f"Parsed {len(proxies)} proxies. Checking live...")
        loop = asyncio.get_event_loop()
        live = []
        with ThreadPoolExecutor(max_workers=PROXY_CHECK_THREADS) as ex:
            futs = [loop.run_in_executor(ex, check_proxy, p) for p in proxies]
            for f in asyncio.as_completed(futs):
                r = await f
                if r:
                    live.append(r)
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