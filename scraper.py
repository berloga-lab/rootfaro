#!/usr/bin/env python3
"""
RootFaro OSM Data Scraper & Quality Pipeline
- Exact country-bounded Overpass queries (prevents cross-border leakage e.g. NL <-> DE)
- Multi-mirror Overpass failover with exponential backoff
- Quality filtering: quarantines ghost craft producers without contacts/hours & retail chains
- Blacklist support: data/manual/exclude.json
- Layer 2 merge: data/manual/points.json
- Meaningful Russian fallback names (replaces generic "Farm Shop")
- Extracts organic, seasonal, self_service, own_production, payments, and valid photo URLs
"""

from __future__ import annotations

import argparse
import json
import math
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT_DIR = Path(__file__).resolve().parent
REGIONS_FILE = ROOT_DIR / "regions.json"
DATA_DIR = ROOT_DIR / "data"
AUTO_DIR = DATA_DIR / "auto"
MERGED_DIR = DATA_DIR / "merged"
QUARANTINE_DIR = DATA_DIR / "quarantine"
MANUAL_POINTS_FILE = DATA_DIR / "manual" / "points.json"
MANUAL_EXCLUDE_FILE = DATA_DIR / "manual" / "exclude.json"
ALL_POINTS_FILE = DATA_DIR / "all_points.json"
INDEX_FILE = DATA_DIR / "index.json"
REPORT_FILE = ROOT_DIR / "REPORT.md"

OVERPASS_MIRRORS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
]

USER_AGENT = "RootFaro-Scraper/2.0 (+https://github.com/berloga-lab/rootfaro)"

# Valid 2-letter ISO country codes for Overpass area filtering
VALID_ISO_COUNTRIES = {
    "DE", "NL", "BE", "LU", "FR", "AT", "CH", "IT", "ES", "PT",
    "PL", "CZ", "SK", "DK", "SE", "NO", "FI", "GB", "IE", "HR", "SI", "HU",
}

# Retail chains / non-farm stopwords
CHAIN_STOPWORDS = [
    "rewe", "edeka", "aldi", "lidl", "netto", "penny", "kaufland", "marktkauf",
    "real,-", "hit markt", "globus", "dm-drogerie", "rossmann", "müller",
    "albert heijn", "jumbo", "dirk van den broek", "hoogvliet", "spar ",
    "plus supermarkt", "coop supermarkt", "dekamarkt", "vomar", "ekoplaza",
    "trinkgut", "getränke hoffmann", "dursty", "getränkemarkt", "getränkeland",
    "flaschenpost", "großhandel", "grosshandel", "metro cash", "selgros",
    "aral", "shell", "esso", "totalenergies", "jet tankstelle", "star tankstelle",
    "bft tankstelle", "avd tankstelle", "tankstelle", "tankshop",
    "selecta", "kiosk ", "späti", "trinkhalle", "tabak", "shisha", "vape",
    "cbd ", "cannabis", "snackautomat", "süßigkeitenautomat", "zigaretten",
    "burger king", "mcdonald", "subway", "starbucks", "backwerk", "kamps",
]

# Non-agricultural vending values to reject
BAD_VENDING_TOKENS = {
    "cigarettes", "tobacco", "condoms", "parking_tickets", "public_transport_tickets",
    "tickets", "excrement_bags", "fuel", "stamps", "newspapers", "parcel_pickup",
    "parcel_mail_in", "bicycle_tube", "electronics", "sim_cards", "vapes",
    "e-cigarettes", "cannabis", "cbd", "toys", "chewing_gum", "coffee",
    "sweets", "snacks", "candy", "sex_toys", "medicine", "first_aid",
    "fishing_bait", "animal_food", "dog_food", "water", "bottle_return",
}

# Agricultural vending values we accept
GOOD_VENDING_TOKENS = {
    "food", "milk", "raw_milk", "eggs", "cheese", "meat", "sausages", "bbq",
    "potatoes", "vegetables", "fruit", "apples", "strawberries", "berries",
    "asparagus", "honey", "bread", "bakery", "ice_cream", "dairy", "butter",
    "yogurt", "jam", "pasta", "farm", "farm_products", "regional_products",
    "juice", "apple_juice", "wine", "cider", "oil", "flour", "pumpkins",
}

# Disused / abandoned OSM prefixes
DISUSED_PREFIXES = (
    "disused:", "abandoned:", "was:", "demolished:", "removed:", "razed:",
)

# Product keyword mapping -> (L1, L2)
PRODUCT_RULES: list[tuple[list[str], str, str]] = [
    # Dairy & Eggs
    (["rohmilch", "raw_milk", "raw milk", "rauwe melk", "milchtankstelle", "melktap"], "dairy_eggs", "raw_milk"),
    (["milch", "milk", "melk", "milchautomat"], "dairy_eggs", "milk"),
    (["eier", "egg", "eggs", "eieren", "eierautomat", "eierhütte", "eierhof"], "dairy_eggs", "eggs"),
    (["käse", "kaese", "cheese", "kaas", "käserei", "kaasmakerij", "boerenkaas"], "dairy_eggs", "cheese"),
    (["butter", "boter"], "dairy_eggs", "butter"),
    (["joghurt", "yogurt", "yoghurt", "quark", "kwark", "kefir"], "dairy_eggs", "yogurt"),
    (["bauernhofeis", "hofeis", "boerenijs", "ice_cream", "ice cream", "eisautomat", "ijsboerderij", "milcheis"], "dairy_eggs", "ice_cream"),
    (["molkerei", "dairy", "zuivel", "milchprodukte"], "dairy_eggs", "dairy_general"),
    # Meat & Poultry
    (["rindfleisch", "rind", "beef", "rundvlees", "angus", "galloway", "limousin", "highland"], "meat", "beef"),
    (["schweinefleisch", "schwein", "pork", "varkensvlees"], "meat", "pork"),
    (["geflügel", "gefluegel", "hähnchen", "hühner", "pute", "ente", "gans", "poultry", "kip", "pluimvee"], "meat", "poultry"),
    (["wildfleisch", "wildbret", "hirsch", "reh", "wildschwein", "game", "venison"], "meat", "game"),
    (["wurst", "würstchen", "schinken", "salami", "mettwurst", "bratwurst", "sausage", "sausages", "worst"], "meat", "sausages"),
    (["grillfleisch", "grillgut", "grillautomat", "bbq", "steak"], "meat", "bbq_meat"),
    (["fleisch", "meat", "vlees", "metzgerei", "fleischerei", "hofmetzgerei", "slagerij"], "meat", "meat_general"),
    # Produce
    (["kartoffel", "kartoffeln", "potato", "potatoes", "aardappel", "aardappelen"], "produce", "potatoes"),
    (["spargel", "asparagus", "asperge", "asperges"], "produce", "asparagus"),
    (["erdbeer", "erdbeeren", "strawberry", "strawberries", "aardbei", "aardbeien"], "produce", "strawberries"),
    (["beeren", "blaubeer", "heidelbeer", "himbeer", "brombeer", "johannisbeer", "berries", "bessen", "frambozen"], "produce", "berries"),
    (["apfel", "äpfel", "aepfel", "birne", "birnen", "apple", "apples", "appel", "appels", "peren", "streuobst"], "produce", "apples"),
    (["gemüse", "gemuese", "vegetable", "vegetables", "groente", "groenten", "kürbis", "kuerbis", "pompoen", "kohl", "tomaten", "salat", "zwiebel"], "produce", "vegetables"),
    (["obst", "fruit", "kirschen", "pflaumen", "zwetschgen", "kersen"], "produce", "fruit"),
    # Bakery
    (["brot", "brötchen", "bread", "brood", "hofbäckerei", "holzofenbrot", "bäckerei", "bakkerij", "bakery"], "bakery", "bread"),
    (["kuchen", "torte", "gebäck", "pastry", "taart", "waffel"], "bakery", "pastry"),
    (["mehl", "mühle", "muehle", "flour", "meel", "molen", "getreide"], "bakery", "flour"),
    # Honey & Pantry
    (["honig", "imker", "imkerei", "bienen", "honey", "honing", "beekeeper", "imkerij"], "honey_pantry", "honey"),
    (["marmelade", "konfitüre", "fruchtaufstrich", "jam", "gelee"], "honey_pantry", "jam"),
    (["rapsöl", "leinöl", "walnussöl", "ölmühle", "oelmuehle", "oil_mill", "speiseöl"], "honey_pantry", "oil"),
    (["nudeln", "eiernudeln", "pasta"], "honey_pantry", "pasta"),
    (["eingemachtes", "konserven", "senf", "essig", "chutney", "preserves", "eintopf"], "honey_pantry", "preserves"),
    # Drinks
    (["wein", "weingut", "winery", "wijngaard", "wijn", "vin", "sekt"], "drinks", "wine"),
    (["bier", "brauerei", "brauhaus", "brauwerk", "brewery", "microbrewery", "brouwerij", "beer", "craftbeer"], "drinks", "beer"),
    (["brennerei", "destillerie", "distillery", "schnaps", "likör", "likoer", "korn", "obstbrand", "gin", "whisky", "spirits", "stokerij"], "drinks", "spirits"),
    (["cider", "apfelwein", "viez", "mosterei", "cidre"], "drinks", "cider"),
    (["apfelsaft", "saft", "juice", "sap", "fruchtsaft"], "drinks", "juice"),
]

L2_RU_SHORT = {
    "eggs": "Яйца",
    "raw_milk": "Сырое молоко",
    "milk": "Молоко",
    "cheese": "Сыр",
    "butter": "Масло",
    "yogurt": "Йогурт",
    "ice_cream": "Мороженое",
    "dairy_general": "Молочка",
    "beef": "Говядина",
    "pork": "Свинина",
    "poultry": "Птица",
    "game": "Дичь",
    "sausages": "Колбасы",
    "bbq_meat": "Мясо для гриля",
    "meat_general": "Мясо",
    "potatoes": "Картофель",
    "asparagus": "Спаржа",
    "strawberries": "Клубника",
    "berries": "Ягоды",
    "apples": "Яблоки",
    "vegetables": "Овощи",
    "fruit": "Фрукты",
    "bread": "Хлеб",
    "pastry": "Выпечка",
    "flour": "Мука",
    "honey": "Мёд",
    "jam": "Варенье",
    "oil": "Масло",
    "pasta": "Паста",
    "preserves": "Заготовки",
    "wine": "Вино",
    "beer": "Пиво",
    "spirits": "Дистилляты",
    "cider": "Сидр",
    "juice": "Сок",
}


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return r * 2 * math.atan2(math.sqrt(a), math.sqrt(1 - a))


def load_regions() -> list[dict[str, Any]]:
    raw = json.loads(REGIONS_FILE.read_text(encoding="utf-8"))
    items = raw if isinstance(raw, list) else raw.get("regions", [])
    normalized = []
    for r in items:
        if not isinstance(r, dict) or not r.get("id"):
            continue
        rid = str(r["id"]).strip()
        country = str(r.get("country") or rid.split("-")[0]).strip().upper()
        bbox_raw = r.get("bbox")
        if isinstance(bbox_raw, dict):
            bbox = [
                float(bbox_raw["south"]),
                float(bbox_raw["west"]),
                float(bbox_raw["north"]),
                float(bbox_raw["east"]),
            ]
        elif isinstance(bbox_raw, str):
            bbox = [float(x.strip()) for x in bbox_raw.split(",")]
        elif isinstance(bbox_raw, (list, tuple)) and len(bbox_raw) == 4:
            bbox = [float(x) for x in bbox_raw]
        else:
            raise ValueError(f"Некорректный bbox для региона {rid}: {bbox_raw}")

        normalized.append({
            "id": rid,
            "name": str(r.get("name") or rid),
            "country": country,
            "enabled": bool(r.get("enabled", True)),
            "bbox": bbox,
        })
    return normalized


def normalize_exclude_tokens(entry: Any) -> set[str]:
    """Extract normalized ID variants so 5188799506, node/5188799506, osm-node-5188799506 all match."""
    val = entry.get("id") if isinstance(entry, dict) else entry
    if val is None:
        return set()
    s = str(val).strip().lower()
    if not s:
        return set()
    tokens = {s}
    # Extract OSM URL if someone pasted openstreetmap.org/node/5188799506
    url_m = re.search(r"openstreetmap\.org/(node|way|relation)/(\d+)", s)
    if url_m:
        t, num = url_m.group(1), url_m.group(2)
        tokens.update({f"osm-{t}-{num}", f"{t}/{num}", num})
    m = re.match(r"^(?:osm-)?(node|way|relation)[-/](\d+)$", s)
    if m:
        t, num = m.group(1), m.group(2)
        tokens.update({f"osm-{t}-{num}", f"{t}/{num}", num})
    elif s.isdigit():
        tokens.update({f"osm-node-{s}", f"osm-way-{s}", f"osm-relation-{s}", s})
    return tokens


def load_exclude_ids() -> set[str]:
    if not MANUAL_EXCLUDE_FILE.exists():
        return set()
    try:
        raw = json.loads(MANUAL_EXCLUDE_FILE.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"  [!] Не удалось прочитать {MANUAL_EXCLUDE_FILE}: {exc}")
        return set()

    entries = raw if isinstance(raw, list) else raw.get("exclude", raw.get("ids", []))
    result: set[str] = set()
    for item in entries:
        result.update(normalize_exclude_tokens(item))
    return result


def load_manual_points() -> list[dict[str, Any]]:
    if not MANUAL_POINTS_FILE.exists():
        return []
    try:
        raw = json.loads(MANUAL_POINTS_FILE.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"  [!] Не удалось прочитать {MANUAL_POINTS_FILE}: {exc}")
        return []
    items = raw if isinstance(raw, list) else raw.get("points", [])
    valid = []
    for p in items:
        if not isinstance(p, dict):
            continue
        if p.get("status") == "disabled" or p.get("enabled") is False:
            continue
        if isinstance(p.get("lat"), (int, float)) and isinstance(p.get("lon"), (int, float)):
            p.setdefault("source", "manual")
            valid.append(p)
    return valid


def build_overpass_query(region: dict[str, Any]) -> str:
    s, w, n, e = region["bbox"]
    bbox_str = f"{s},{w},{n},{e}"
    country = region["country"].upper()

    if country in VALID_ISO_COUNTRIES:
        area_def = f'area["ISO3166-1"="{country}"]["admin_level"="2"]->.c;\n'
        loc = f"(area.c)({bbox_str})"
    else:
        area_def = ""
        loc = f"({bbox_str})"

    return (
        "[out:json][timeout:110];\n"
        f"{area_def}"
        "(\n"
        f'  nwr["shop"="farm"]{loc};\n'
        f'  nwr["farm_shop"="yes"]{loc};\n'
        f'  nwr["shop"="honey"]{loc};\n'
        f'  nwr["craft"~"^(brewery|winery|distillery|beekeeper|cider|oil_mill|cheese|dairy)$"]{loc};\n'
        f'  nwr["amenity"="vending_machine"]["vending"~"milk|egg|food|cheese|meat|sausage|potato|vegetable|fruit|apple|strawberr|berr|asparagus|honey|bread|ice_cream|dairy|butter|farm|regional|juice|wine|cider|bbq|grill",i]{loc};\n'
        f'  nwr["amenity"="vending_machine"]["name"~"milch|melk|eier|kartoffel|hof|boerderij|regiomat|frische|bauern|fleisch|grill|honig|käse|kaas|spargel|erdbeer",i]{loc};\n'
        f'  nwr["building"="farm"]["produce"]{loc};\n'
        f'  nwr["place"="farm"]["produce"]{loc};\n'
        f'  nwr["landuse"="farmyard"]["produce"]{loc};\n'
        ");\n"
        "out center tags;\n"
    )


def fetch_overpass(query: str) -> dict[str, Any]:
    data = urllib.parse.urlencode({"data": query}).encode("utf-8")
    last_err: Exception | None = None

    for mirror in OVERPASS_MIRRORS:
        for attempt in (1, 2):
            try:
                req = urllib.request.Request(
                    mirror,
                    data=data,
                    headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=120) as resp:
                    body = resp.read().decode("utf-8", errors="replace")
                    parsed = json.loads(body)
                    # Пустой или оборванный ответ считаем сбоем зеркала
                    remark = str(parsed.get("remark", ""))
                    if "runtime error" in remark:
                        raise RuntimeError(f"Overpass: {remark}")
                    if not parsed.get("elements"):
                        raise RuntimeError("Overpass вернул пустой ответ")
                    return parsed
            except Exception as exc:
                last_err = exc
                pause = 5 * attempt
                print(f"  [!] Ошибка {mirror} (попытка {attempt}): {exc}. Пауза {pause}с...", flush=True)
                time.sleep(pause)

    raise RuntimeError(f"Все зеркала Overpass недоступны. Последняя ошибка: {last_err}")


def clean_url(url: str | None) -> str | None:
    if not url:
        return None
    u = url.strip()
    if not u:
        return None
    if not re.match(r"^https?://", u, re.I):
        u = "https://" + u
    return u


def clean_photo_url(val: str | None) -> str | None:
    if not val:
        return None
    u = val.strip()
    if re.match(r"^https://.+\.(jpg|jpeg|png|webp)(\?.*)?$", u, re.I):
        return u
    return None


def has_disused_tag(tags: dict[str, str]) -> bool:
    for k in tags:
        if k.startswith(DISUSED_PREFIXES):
            return True
    if tags.get("shop") in ("vacant", "no") or tags.get("abandoned") == "yes" or tags.get("disused") == "yes":
        return True
    return False


def matches_chain_stopword(tags: dict[str, str]) -> bool:
    shop = (tags.get("shop") or "").lower()
    if shop in ("supermarket", "convenience", "beverages", "alcohol", "kiosk", "tobacco", "fuel", "department_store", "wholesale"):
        # Allow only if explicitly marked as farm shop or farm vending
        if tags.get("farm_shop") != "yes" and tags.get("amenity") != "vending_machine":
            return True

    haystack = " ".join([
        tags.get("name", ""),
        tags.get("brand", ""),
        tags.get("operator", ""),
        tags.get("description", ""),
    ]).lower()

    for sw in CHAIN_STOPWORDS:
        if sw in haystack:
            return True
    return False


def is_valid_vending(tags: dict[str, str]) -> bool:
    if tags.get("amenity") != "vending_machine":
        return True
    vending_raw = (tags.get("vending") or "").lower()
    tokens = {t.strip() for t in re.split(r"[;,\s]+", vending_raw) if t.strip()}
    name_blob = " ".join([
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("operator", ""),
        tags.get("produce", ""),
    ]).lower()

    # Reject obvious non-farm vending machines unless they explicitly contain good farm tokens
    has_good = any(any(g in t for g in GOOD_VENDING_TOKENS) for t in tokens)
    has_farm_name = bool(re.search(
        r"milch|melk|eier|kartoffel|hof|boerderij|regiomat|bauern|fleisch|grill|honig|käse|kaas|spargel|erdbeer|apfel|gemüse|obst|rohmilch",
        name_blob,
    ))

    if tokens and tokens.issubset(BAD_VENDING_TOKENS) and not has_farm_name:
        return False

    # Generic "food" or "drinks" vending machine without farm cues -> check if it's just a city snack machine
    if tokens == {"drinks"} and not has_farm_name:
        return False
    if tokens in ({"food"}, {"food", "drinks"}, {"drinks", "food"}) and not has_farm_name:
        # Keep only if brand/operator mentions a farm or Regiomat/Hof
        if not re.search(r"hof|farm|boer|land|regiomat|metzg|fleisch|bauern|milch|eier|imker", name_blob):
            return False

    return has_good or has_farm_name


def extract_products(tags: dict[str, str]) -> tuple[list[str], list[str]]:
    blob_parts = [
        tags.get("produce", ""),
        tags.get("product", ""),
        tags.get("vending", ""),
        tags.get("craft", ""),
        tags.get("shop", ""),
        tags.get("food", ""),
        tags.get("drink", ""),
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("note", ""),
    ]
    # Also include drink:*=yes / produce:*=yes style tags
    for k, v in tags.items():
        if v and v.lower() in ("yes", "only") and (k.startswith("drink:") or k.startswith("produce:") or k.startswith("vending:")):
            blob_parts.append(k.split(":", 1)[1])

    blob = " " + " ".join(blob_parts).lower() + " "

    l1_set: list[str] = []
    l2_set: list[str] = []

    for keywords, l1, l2 in PRODUCT_RULES:
        matched = False
        for kw in keywords:
            if len(kw) <= 3:
                if re.search(rf"(?<![a-zäöüß]){re.escape(kw)}(?![a-zäöüß])", blob):
                    matched = True
                    break
            elif kw in blob:
                matched = True
                break
        if matched:
            if l1 not in l1_set:
                l1_set.append(l1)
            if l2 not in l2_set:
                l2_set.append(l2)

    # Specific tag boosts
    if tags.get("shop") == "honey" or tags.get("craft") == "beekeeper":
        if "honey_pantry" not in l1_set:
            l1_set.append("honey_pantry")
        if "honey" not in l2_set:
            l2_set.append("honey")

    return l1_set, l2_set


def extract_payments(tags: dict[str, str]) -> list[str]:
    pays: list[str] = []
    cash_keys = ("payment:cash", "payment:coins", "payment:notes")
    card_keys = (
        "payment:cards", "payment:debit_cards", "payment:credit_cards",
        "payment:girocard", "payment:maestro", "payment:visa", "payment:mastercard",
        "payment:contactless", "payment:ec_cards", "payment:v_pay",
    )
    mobile_keys = ("payment:apple_pay", "payment:google_pay", "payment:paypal", "payment:qr_code")

    if any(tags.get(k, "").lower() in ("yes", "only") for k in cash_keys):
        pays.append("cash")
    if any(tags.get(k, "").lower() in ("yes", "only") for k in card_keys):
        pays.append("card")
    if any(tags.get(k, "").lower() in ("yes", "only") for k in mobile_keys):
        pays.append("mobile")

    blob = " ".join([
        tags.get("payment:honesty_box", ""),
        tags.get("honesty_box", ""),
        tags.get("description", ""),
        tags.get("note", ""),
        tags.get("name", ""),
    ]).lower()
    if (
        tags.get("payment:honesty_box", "").lower() == "yes"
        or tags.get("honesty_box", "").lower() == "yes"
        or any(w in blob for w in ("vertrauenskasse", "kasse des vertrauens", "honesty box", "geldkistje", "zelfbediening"))
    ):
        pays.append("honesty_box")

    return pays


def build_fallback_name(
    tags: dict[str, str],
    categories: list[str],
    products_l2: list[str],
    is_24_7: bool,
) -> str:
    # 1. Explicit name, operator, or brand
    for k in ("name", "official_name", "short_name"):
        v = (tags.get(k) or "").strip()
        if v and v.lower() not in ("farm shop", "hofladen", "vending machine", "automat"):
            return v

    op = (tags.get("operator") or "").strip()
    if op and len(op) >= 3 and op.lower() not in ("private", "privat", "unknown"):
        if "vending_247" in categories and "farm_shop" not in categories:
            return f"Автомат • {op}"
        return op

    # 2. Meaningful Russian fallback by category + product
    prod_names = [L2_RU_SHORT[k] for k in products_l2 if k in L2_RU_SHORT][:2]
    prod_suffix = f" • {', '.join(prod_names)}" if prod_names else ""

    if "vending_247" in categories and "farm_shop" not in categories:
        if "raw_milk" in products_l2 or "milk" in products_l2:
            if len(products_l2) == 1 or set(products_l2) <= {"milk", "raw_milk"}:
                return "Молокомат 24/7" if is_24_7 else "Молокомат"
        if products_l2 == ["eggs"]:
            return "Автомат с яйцами 24/7" if is_24_7 else "Автомат с яйцами"
        return f"Фермерский автомат{prod_suffix}"

    if "producer" in categories and "farm_shop" not in categories:
        craft = (tags.get("craft") or "").lower()
        if craft == "beekeeper" or products_l2 == ["honey"]:
            return "Пасека • Мёд"
        if craft == "brewery":
            return "Крафтовая пивоварня"
        if craft == "winery":
            return "Винодельня"
        if craft == "distillery":
            return "Винокурня"
        if craft in ("cheese", "dairy"):
            return "Сыроварня"
        return f"Фермерское производство{prod_suffix}"

    if products_l2 == ["honey"]:
        return "Пасека • Мёд"
    if prod_suffix:
        return f"Фермерская лавка{prod_suffix}"

    street = (tags.get("addr:street") or "").strip()
    if street:
        return f"Фермерская лавка ({street})"
    return "Фермерская лавка"


def normalize_osm_element(
    el: dict[str, Any],
    region: dict[str, Any],
    exclude_ids: set[str],
) -> tuple[dict[str, Any] | None, str | None]:
    """Return (point_dict, quarantine_reason). If reason is None, point is active."""
    el_type = el.get("type", "node")
    el_id = el.get("id")
    tags = el.get("tags") or {}

    lat = el.get("lat")
    lon = el.get("lon")
    if lat is None or lon is None:
        center = el.get("center") or {}
        lat = center.get("lat")
        lon = center.get("lon")
    if lat is None or lon is None:
        return None, "no_coordinates"

    point_id = f"osm-{el_type}-{el_id}"
    osm_url = f"https://www.openstreetmap.org/{el_type}/{el_id}"

    # Check manual blacklist
    id_candidates = {point_id.lower(), f"{el_type}/{el_id}".lower(), str(el_id)}
    if id_candidates & exclude_ids:
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "manual_blacklist",
        }, "manual_blacklist"

    if has_disused_tag(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "disused_or_closed",
        }, "disused_or_closed"

    if matches_chain_stopword(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "retail_or_chain_stopword",
        }, "retail_or_chain_stopword"

    if not is_valid_vending(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "non_farm_vending",
        }, "non_farm_vending"

    # Cross-border safety check against explicit addr:country tag
    addr_country = (tags.get("addr:country") or "").strip().upper()
    if addr_country and len(addr_country) == 2 and addr_country != region["country"]:
        return None, "wrong_country_tag"

    # Determine categories
    categories: list[str] = []
    shop = (tags.get("shop") or "").lower()
    craft = (tags.get("craft") or "").lower()
    amenity = (tags.get("amenity") or "").lower()

    if shop in ("farm", "honey") or tags.get("farm_shop") == "yes" or (
        (tags.get("building") == "farm" or tags.get("place") == "farm" or tags.get("landuse") == "farmyard")
        and tags.get("produce")
    ):
        categories.append("farm_shop")

    if craft in ("brewery", "winery", "distillery", "beekeeper", "cider", "oil_mill", "cheese", "dairy"):
        categories.append("producer")

    oh_raw = (tags.get("opening_hours") or "").strip()
    oh_self = (tags.get("opening_hours:self_service") or tags.get("opening_hours:vending") or "").strip()
    is_24_7 = (
        amenity == "vending_machine"
        or bool(re.search(r"24\s*/\s*7|00:00\s*-\s*24:00", oh_raw, re.I))
        or bool(re.search(r"24\s*/\s*7|00:00\s*-\s*24:00", oh_self, re.I))
    )
    if amenity == "vending_machine" or is_24_7:
        if "vending_247" not in categories:
            categories.append("vending_247")

    if not categories:
        categories.append("farm_shop")

    # Contacts & hours
    website = clean_url(tags.get("website") or tags.get("contact:website") or tags.get("url"))
    phone = (tags.get("phone") or tags.get("contact:phone") or "").strip() or None
    email = (tags.get("email") or tags.get("contact:email") or "").strip() or None

    # Quality gate for craft/producer-only points: quarantine "ghost" entries without any contact or hours
    if categories == ["producer"]:
        if not website and not phone and not email and not oh_raw:
            return {
                "id": point_id,
                "name": tags.get("name") or point_id,
                "region_id": region["id"],
                "osm_url": osm_url,
                "tags": tags,
                "quarantine_reason": "producer_no_contacts_or_hours",
            }, "producer_no_contacts_or_hours"

    # Products
    products_l1, products_l2 = extract_products(tags)
    payments = extract_payments(tags)

    # Address
    street = (tags.get("addr:street") or "").strip()
    housenumber = (tags.get("addr:housenumber") or "").strip()
    postcode = (tags.get("addr:postcode") or "").strip()
    city = (tags.get("addr:city") or tags.get("addr:village") or tags.get("addr:town") or tags.get("addr:hamlet") or "").strip()

    street_part = " ".join(x for x in (street, housenumber) if x)
    city_part = " ".join(x for x in (postcode, city) if x)
    formatted_addr = ", ".join(x for x in (street_part, city_part) if x) or None

    # Extra rich attributes
    name_and_desc = " ".join([
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("organic", ""),
        tags.get("label", ""),
    ]).lower()

    organic = (
        (tags.get("organic") or "").lower() in ("yes", "only")
        or (tags.get("bio") or "").lower() == "yes"
        or any(k in name_and_desc for k in ("bioland", "demeter", "naturland", "biohof", "bio-hof", "biologisch"))
    )

    seasonal_tag = (tags.get("seasonal") or "").strip().lower()
    seasonal = (
        (bool(seasonal_tag) and seasonal_tag != "no")
        or (bool(products_l2) and set(products_l2).issubset({"strawberries", "asparagus"}))
        or bool(re.search(r"\b(mar|apr|may|jun|jul|aug|sep|oct)\s*-\s*(may|jun|jul|aug|sep|oct|nov)\b", oh_raw, re.I))
    )

    self_service = (
        (tags.get("self_service") or "").lower() in ("yes", "only")
        or "honesty_box" in payments
        or amenity == "vending_machine"
    )

    own_production = (
        "producer" in categories
        or tags.get("farm") == "yes"
        or tags.get("direct_sale") == "yes"
        or bool(tags.get("produce"))
    )

    # Photos (only valid direct https image links)
    photos = []
    for img_key in ("image", "image:0"):
        purl = clean_photo_url(tags.get(img_key))
        if purl and purl not in photos:
            photos.append(purl)

    # Amenities & notes
    amenities = {
        "tasting": (tags.get("tasting") or "").lower() == "yes",
        "tours": (tags.get("tourism") == "attraction" or (tags.get("guided_tours") or "").lower() == "yes"),
        "parking": (tags.get("parking") or "").lower() in ("yes", "surface", "customers"),
    }
    notes = (tags.get("description:ru") or tags.get("description") or "").strip() or None

    name = build_fallback_name(tags, categories, products_l2, is_24_7)

    point: dict[str, Any] = {
        "id": point_id,
        "name": name,
        "lat": round(float(lat), 6),
        "lon": round(float(lon), 6),
        "region_id": region["id"],
        "country": region["country"],
        "categories": categories,
        "is_24_7": is_24_7,
        "products_l1": products_l1,
        "products_l2": products_l2,
        "hours": {
            "shop": oh_raw if ("farm_shop" in categories or "producer" in categories) and oh_raw else None,
            "self_service": oh_self or (oh_raw if is_24_7 and oh_raw else None),
            "raw": oh_raw or oh_self or None,
        },
        "payments": payments,
        "address": {
            "street": street_part or None,
            "postcode": postcode or None,
            "city": city or None,
            "formatted": formatted_addr,
        },
        "contacts": {
            "website": website,
            "phone": phone,
        },
        "amenities": amenities,
        "notes": notes,
        "organic": organic,
        "seasonal": seasonal,
        "self_service": self_service,
        "own_production": own_production,
        "preorder": (tags.get("reservation") or "").lower() in ("yes", "required"),
        "photos": photos,
        "source": "osm",
        "osm_url": osm_url,
    }
    return point, None


def dedupe_points(points: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Deduplicate by exact ID first, then by close proximity (<35m) with same/similar name."""
    by_id: dict[str, dict[str, Any]] = {}
    for p in points:
        pid = p["id"]
        if pid not in by_id:
            by_id[pid] = p
        else:
            # Prefer manual over auto, or richer record
            existing = by_id[pid]
            if str(p.get("source", "")).startswith("manual") and not str(existing.get("source", "")).startswith("manual"):
                by_id[pid] = p
            elif richness_score(p) > richness_score(existing):
                by_id[pid] = p

    unique = list(by_id.values())
    # Secondary proximity dedupe for same-named node+way duplicates inside 35m
    kept: list[dict[str, Any]] = []
    for p in sorted(unique, key=richness_score, reverse=True):
        is_dup = False
        pname = (p.get("name") or "").strip().lower()
        for k in kept:
            if k.get("country") != p.get("country"):
                continue
            if abs(k["lat"] - p["lat"]) > 0.0005 or abs(k["lon"] - p["lon"]) > 0.0008:
                continue
            if haversine_m(k["lat"], k["lon"], p["lat"], p["lon"]) <= 35:
                kname = (k.get("name") or "").strip().lower()
                if pname == kname or pname in kname or kname in pname:
                    is_dup = True
                    break
        if not is_dup:
            kept.append(p)
    return kept


def richness_score(p: dict[str, Any]) -> int:
    score = 0
    if str(p.get("source", "")).startswith("manual"):
        score += 100
    if p.get("contacts", {}).get("website"):
        score += 10
    if p.get("contacts", {}).get("phone"):
        score += 5
    if p.get("hours", {}).get("raw"):
        score += 8
    if p.get("address", {}).get("formatted"):
        score += 6
    score += len(p.get("products_l2") or []) * 3
    score += len(p.get("payments") or []) * 2
    score += len(p.get("photos") or []) * 10
    return score


def merge_manual_for_region(
    auto_points: list[dict[str, Any]],
    manual_points: list[dict[str, Any]],
    region: dict[str, Any],
) -> list[dict[str, Any]]:
    rid = region["id"]
    s, w, n, e = region["bbox"]
    region_manuals = []
    for mp in manual_points:
        m_rid = mp.get("region_id")
        if m_rid == rid or (not m_rid and s <= mp["lat"] <= n and w <= mp["lon"] <= e):
            copy_mp = dict(mp)
            copy_mp.setdefault("region_id", rid)
            copy_mp.setdefault("country", region["country"])
            copy_mp.setdefault("source", "manual")
            region_manuals.append(copy_mp)

    if not region_manuals:
        return list(auto_points)

    merged = list(auto_points)
    for mp in region_manuals:
        matched_idx = None
        for idx, ap in enumerate(merged):
            if mp.get("id") and ap.get("id") == mp.get("id"):
                matched_idx = idx
                break
            if haversine_m(ap["lat"], ap["lon"], mp["lat"], mp["lon"]) <= 40:
                matched_idx = idx
                break
        if matched_idx is not None:
            combined = dict(merged[matched_idx])
            combined.update({k: v for k, v in mp.items() if v is not None})
            combined["source"] = "manual_override"
            merged[matched_idx] = combined
        else:
            mp.setdefault("id", f"manual-{rid}-{abs(hash((mp.get('name'), mp['lat'], mp['lon']))) % 10**8}")
            merged.append(mp)

    return dedupe_points(merged)


def write_json(path: Path, payload: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def rebuild_global_outputs(
    all_regions: list[dict[str, Any]],
    quarantine_reasons_by_region: dict[str, Counter],
    excluded_counts_by_region: dict[str, int],
) -> int:
    updated_at = utc_now_iso()
    all_merged_points: list[dict[str, Any]] = []
    region_summaries: list[dict[str, Any]] = []

    for r in all_regions:
        rid = r["id"]
        merged_file = MERGED_DIR / f"{rid}.json"
        if not merged_file.exists():
            continue
        raw = json.loads(merged_file.read_text(encoding="utf-8"))
        pts = raw if isinstance(raw, list) else raw.get("points", [])
        all_merged_points.extend(pts)

        q_file = QUARANTINE_DIR / f"{rid}.json"
        q_count = 0
        if q_file.exists():
            q_raw = json.loads(q_file.read_text(encoding="utf-8"))
            q_list = q_raw if isinstance(q_raw, list) else q_raw.get("items", [])
            q_count = len(q_list)

        farm_cnt = sum(1 for p in pts if "farm_shop" in (p.get("categories") or []))
        prod_cnt = sum(1 for p in pts if "producer" in (p.get("categories") or []))
        v247_cnt = sum(1 for p in pts if p.get("is_24_7") or "vending_247" in (p.get("categories") or []))

        region_summaries.append({
            "id": rid,
            "name": r["name"],
            "country": r["country"],
            "active": len(pts),
            "farm_shop": farm_cnt,
            "producer": prod_cnt,
            "vending_247": v247_cnt,
            "quarantine": q_count,
            "excluded": excluded_counts_by_region.get(rid, 0),
        })

    unique_all = dedupe_points(all_merged_points)
    unique_all.sort(key=lambda p: (p.get("country", ""), p.get("region_id", ""), p.get("name", "")))

    write_json(ALL_POINTS_FILE, {
        "updated_at": updated_at,
        "total_unique_points": len(unique_all),
        "points": unique_all,
    })

    write_json(INDEX_FILE, {
        "updated_at": updated_at,
        "total_unique_points": len(unique_all),
        "regions": region_summaries,
    })

    # Write REPORT.md
    lines = [
        "# RootFaro Data Report",
        "",
        f"- **Обновлено (UTC):** `{updated_at}`",
        f"- **Всего уникальных точек в базе:** **{len(unique_all)}**",
        "",
        "| Регион | Страна | Активных | Фермы | Производства | 24/7 | Карантин |",
        "| :--- | :---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for rs in region_summaries:
        lines.append(
            f"| {rs['name']} (`{rs['id']}`) | {rs['country']} | **{rs['active']}** | "
            f"{rs['farm_shop']} | {rs['producer']} | {rs['vending_247']} | {rs['quarantine']} |"
        )

    if quarantine_reasons_by_region:
        lines.append("")
        lines.append("## Причины отсева (карантин последнего прогона)")
        total_reasons: Counter = Counter()
        for c in quarantine_reasons_by_region.values():
            total_reasons.update(c)
        for reason, cnt in total_reasons.most_common():
            lines.append(f"- `{reason}`: {cnt}")

    REPORT_FILE.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return len(unique_all)


def main() -> None:
    parser = argparse.ArgumentParser(description="RootFaro OSM Scraper")
    parser.add_argument("--region", default="", help="ID одного региона для точечного обновления")
    args = parser.parse_args()

    all_regions = load_regions()
    target_rid = (args.region or "").strip()

    if target_rid:
        selected = [r for r in all_regions if r["id"] == target_rid]
        if not selected:
            print(f"Ошибка: регион '{target_rid}' не найден в regions.json", file=sys.stderr)
            sys.exit(1)
    else:
        selected = [r for r in all_regions if r["enabled"]]

    exclude_ids = load_exclude_ids()
    manual_points = load_manual_points()
    if exclude_ids:
        print(f"Загружен чёрный список исключений (токенов: {len(exclude_ids)})", flush=True)

    quarantine_reasons_by_region: dict[str, Counter] = {}
    excluded_counts_by_region: dict[str, int] = {}

    # Очередь: регион, не ответивший с первого раза, повторяется в конце прогона
    queue = [(r, 1) for r in selected]
    failed: list[str] = []
    done = 0

    while queue:
        region, round_no = queue.pop(0)
        rid = region["id"]
        print(f"=== [{done + 1}/{len(selected)}] Сбор: {region['name']} ({rid}, страна: {region['country']}) ===", flush=True)
        query = build_overpass_query(region)
        try:
            payload = fetch_overpass(query)
        except RuntimeError as exc:
            print(f"  [!] {rid}: {exc}", flush=True)
            if round_no == 1:
                queue.append((region, 2))
                time.sleep(60)
            else:
                failed.append(rid)
            continue
        done += 1
        elements = payload.get("elements") or []
        print(f"  Получено сырых объектов из OSM (внутри границ {region['country']}): {len(elements)}", flush=True)

        auto_points: list[dict[str, Any]] = []
        quarantine_items: list[dict[str, Any]] = []
        reasons: Counter = Counter()

        for el in elements:
            pt, q_reason = normalize_osm_element(el, region, exclude_ids)
            if q_reason:
                reasons[q_reason] += 1
                if pt is not None:
                    quarantine_items.append(pt)
            elif pt is not None:
                auto_points.append(pt)

        auto_points = dedupe_points(auto_points)
        merged_points = merge_manual_for_region(auto_points, manual_points, region)

        # Защита: резкое падение числа точек не должно затирать прежние данные
        old_file = AUTO_DIR / f"{rid}.json"
        if old_file.exists():
            old_raw = json.loads(old_file.read_text(encoding="utf-8"))
            old_pts = old_raw if isinstance(old_raw, list) else old_raw.get("points", [])
            if len(auto_points) < len(old_pts) * 0.5:
                print(f"::warning::{rid}: получено {len(auto_points)} точек вместо {len(old_pts)}, оставлены прежние данные", flush=True)
                continue

        write_json(AUTO_DIR / f"{rid}.json", auto_points)
        write_json(MERGED_DIR / f"{rid}.json", merged_points)
        write_json(QUARANTINE_DIR / f"{rid}.json", quarantine_items)

        quarantine_reasons_by_region[rid] = reasons
        excluded_counts_by_region[rid] = reasons.get("manual_blacklist", 0)

        farm_cnt = sum(1 for p in merged_points if "farm_shop" in p["categories"])
        prod_cnt = sum(1 for p in merged_points if "producer" in p["categories"])
        v247_cnt = sum(1 for p in merged_points if p["is_24_7"] or "vending_247" in p["categories"])
        print(
            f"  Активных: {len(merged_points)} (фермы: {farm_cnt}, производства: {prod_cnt}, 24/7: {v247_cnt}) "
            f"| Карантин: {len(quarantine_items)} {dict(reasons) if reasons else ''}",
            flush=True,
        )

        if queue:
            time.sleep(10)

    if failed:
        print(f"::warning::Не собраны регионы (оставлены прежние данные, если были): {', '.join(failed)}", flush=True)
    if selected and not done:
        sys.exit("Ни один регион не собран: Overpass недоступен")

    total_unique = rebuild_global_outputs(all_regions, quarantine_reasons_by_region, excluded_counts_by_region)
    print(f"\nГотово! Всего уникальных точек: {total_unique}. Отчёт сохранён в REPORT.md", flush=True)


if __name__ == "__main__":
    main()
