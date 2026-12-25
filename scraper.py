#!/usr/bin/env python3
"""
RootFaro — Автоматический сборщик точек из OpenStreetMap (Overpass API).
Схема данных: v1.0
Зависимости: только стандартная библиотека Python 3.
"""

import argparse
import datetime
import json
import math
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

ROOT_DIR = Path(__file__).resolve().parent
REGIONS_FILE = ROOT_DIR / "regions.json"
DATA_DIR = ROOT_DIR / "data"
AUTO_DIR = DATA_DIR / "auto"
MANUAL_FILE = DATA_DIR / "manual" / "points.json"
MERGED_DIR = DATA_DIR / "merged"
QUARANTINE_DIR = DATA_DIR / "quarantine"
REPORT_FILE = ROOT_DIR / "REPORT.md"

OVERPASS_MIRRORS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
]

USER_AGENT = "RootFaro-DataCollector/1.0 (+https://github.com/rootfaro)"

# Сетевые супермаркеты, которые не должны попадать в каталог прямых продаж
SUPERMARKET_BLOCKLIST = re.compile(
    r"\b(aldi|lidl|rewe|edeka|kaufland|penny|netto|norma|albert\s*heijn|"
    r"jumbo|dirk|vomar|spar|carrefour|leclerc|intermarche|auchan|delhaize|"
    r"colruyt|billa|hofer|coop|migros|tesco|sainsbury|asda|morrisons|waitrose)\b",
    re.IGNORECASE,
)

# Нерелевантные автоматы (если нет явных фермерских товаров)
VENDING_BLOCK_VALUES = {
    "cigarettes", "drinks", "sweets", "coffee", "condoms", "parking_tickets",
    "public_transport_tickets", "stamps", "fuel", "bicycle_tube", "newspapers",
    "chemist", "parcel_pickup", "parcel_mail_in", "excrement_bags", "elongated_coin",
    "sim_cards", "vapes", "cbd", "cannabis", "electronics", "toys",
}

FARM_VENDING_KEYWORDS = {
    "milk", "raw_milk", "eggs", "egg", "food", "potatoes", "potato", "honey",
    "bread", "meat", "cheese", "fruit", "fruits", "vegetables", "ice_cream",
    "sausages", "sausage", "farm", "apple", "apples", "berries", "asparagus",
    "strawberries", "strawberry", "dairy", "butter", "yogurt", "jam", "juice",
    "wine", "beer", "cider", "flour", "pasta", "oil", "bbq", "grill",
}

# Двухуровневый словарь продукции (EN / DE / NL / FR) -> (level_1, level_2)
PRODUCT_KEYWORDS: List[Tuple[re.Pattern, str, str]] = [
    # Мясо и птица
    (re.compile(r"\b(beef|rind|rundvlees|boeuf|angus|limousin|galloway)\b", re.I), "meat", "beef"),
    (re.compile(r"\b(pork|schwein|varkensvlees|porc)\b", re.I), "meat", "pork"),
    (re.compile(r"\b(poultry|chicken|hähnchen|geflügel|kip|gevogelte|volaille|duck|ente|goose|gans)\b", re.I), "meat", "poultry"),
    (re.compile(r"\b(game|wild|wildfleisch|wildbraad|gibier|venison|hirsch|reh)\b", re.I), "meat", "game"),
    (re.compile(r"\b(sausage|sausages|wurst|bratwurst|worst|saucisse|salami|schinken|ham)\b", re.I), "meat", "sausages"),
    (re.compile(r"\b(grill|bbq|grillfleisch|grillgut)\b", re.I), "meat", "bbq_meat"),
    (re.compile(r"\b(meat|fleisch|vlees|viande|metzgerei|slagerij|boucherie)\b", re.I), "meat", "meat_general"),

    # Молочка и яйца
    (re.compile(r"\b(raw[_\s-]?milk|rohmilch|rauwe\s*melk|lait\s*cru|milchtankstelle|melktap|milchautomat)\b", re.I), "dairy_eggs", "raw_milk"),
    (re.compile(r"\b(milk|milch|melk|lait)\b", re.I), "dairy_eggs", "milk"),
    (re.compile(r"\b(cheese|käse|kaas|fromage|käserei|kaasmakerij)\b", re.I), "dairy_eggs", "cheese"),
    (re.compile(r"\b(butter|boter|beurre)\b", re.I), "dairy_eggs", "butter"),
    (re.compile(r"\b(yogurt|yoghurt|joghurt|yaourt|quark|kwark)\b", re.I), "dairy_eggs", "yogurt"),
    (re.compile(r"\b(eggs?|eier|eieren|oeufs?|eierautomat)\b", re.I), "dairy_eggs", "eggs"),
    (re.compile(r"\b(ice[_\s-]?cream|eis|bauernhofeis|ijs|ijsboerderij|glace)\b", re.I), "dairy_eggs", "ice_cream"),
    (re.compile(r"\b(dairy|molkerei|zuivel|laiterie)\b", re.I), "dairy_eggs", "dairy_general"),

    # Овощи и фрукты
    (re.compile(r"\b(potato|potatoes|kartoffel|kartoffeln|aardappel|aardappelen|pommes\s*de\s*terre)\b", re.I), "produce", "potatoes"),
    (re.compile(r"\b(asparagus|spargel|asperge|asperges)\b", re.I), "produce", "asparagus"),
    (re.compile(r"\b(strawberr(?:y|ies)|erdbeer|erdbeeren|aardbei|aardbeien|fraise|fraises)\b", re.I), "produce", "strawberries"),
    (re.compile(r"\b(berr(?:y|ies)|beeren|blaubeer|heidelbeer|himbeer|bessen|framboos|myrtille)\b", re.I), "produce", "berries"),
    (re.compile(r"\b(apples?|äpfel|apfel|appel|appels|pomme|pommes|pear|birne|peer)\b", re.I), "produce", "apples"),
    (re.compile(r"\b(vegetables?|gemüse|groente|groenten|légumes|kürbis|pumpkin|pompoen|tomato|tomaten)\b", re.I), "produce", "vegetables"),
    (re.compile(r"\b(fruits?|obst|fruit|fruits|kirschen|cherries|kersen)\b", re.I), "produce", "fruit"),

    # Хлеб и выпечка
    (re.compile(r"\b(bread|brot|brood|pain|sourdough|sauerteig)\b", re.I), "bakery", "bread"),
    (re.compile(r"\b(bakery|bäckerei|bakkerij|boulangerie|kuchen|cake|gebäck|pastry|tarte)\b", re.I), "bakery", "pastry"),
    (re.compile(r"\b(flour|mehl|meel|farine|mühle|molen)\b", re.I), "bakery", "flour"),

    # Мёд и бакалея
    (re.compile(r"\b(honey|honig|honing|miel|imker|imkerei|beekeeper|bijen)\b", re.I), "honey_pantry", "honey"),
    (re.compile(r"\b(jam|marmelade|konfitüre|confiture|gelee)\b", re.I), "honey_pantry", "jam"),
    (re.compile(r"\b(oil|öl|olie|huile|rapsöl|olivenöl)\b", re.I), "honey_pantry", "oil"),
    (re.compile(r"\b(pasta|nudeln|eiernudeln|pâtes)\b", re.I), "honey_pantry", "pasta"),
    (re.compile(r"\b(preserves|eingemachtes|feinkost|streekproducten|regional|hofprodukte)\b", re.I), "honey_pantry", "preserves"),

    # Напитки и алкоголь
    (re.compile(r"\b(wine|wein|wijn|vin|winery|weingut|wijngaard|vignoble)\b", re.I), "drinks", "wine"),
    (re.compile(r"\b(beer|bier|bière|brewery|brauerei|brouwerij|brasserie|craft\s*beer)\b", re.I), "drinks", "beer"),
    (re.compile(r"\b(spirits|distillery|brennerei|destillerie|stokerij|schnaps|obstbrand|likör|liqueur|gin|whisky|brandy)\b", re.I), "drinks", "spirits"),
    (re.compile(r"\b(cider|apfelwein|most|cidre)\b", re.I), "drinks", "cider"),
    (re.compile(r"\b(juice|saft|apfelsaft|sap|jus)\b", re.I), "drinks", "juice"),
]

AUTO_NAME_HINTS = re.compile(
    r"(automat|regiomat|milchtankstelle|melktap|self[\s-]?service|selbstbedienung|"
    r"24/7|24\s*h|vend|kiosk|stall|stalletje|hofladenbox)",
    re.IGNORECASE,
)

HONESTY_BOX_HINTS = re.compile(
    r"(vertrauenskasse|kasse\s+des\s+vertrauens|honesty|eerlijkheid|"
    r"geldkistje|potje|sparschwein|kasse\s+steht|geldbox|trust\s*box)",
    re.IGNORECASE,
)

SEASONAL_OH_PATTERN = re.compile(
    r"\b(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)\s*-\s*(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)\b",
    re.IGNORECASE,
)


def build_overpass_query(bbox: List[float]) -> str:
    s, w, n, e = bbox
    bb = f"{s},{w},{n},{e}"
    return f"""[out:json][timeout:90];
(
  nwr["shop"="farm"]({bb});
  nwr["farm_shop"="yes"]({bb});
  nwr["craft"~"^(beekeeper|distillery|brewery|winery|cheese|cider)$"]({bb});
  nwr["amenity"="vending_machine"]["vending"~"milk|eggs|egg|food|potatoes|potato|honey|bread|meat|cheese|fruit|vegetables|ice_cream|sausages|farm|apple|berries|asparagus|strawberries|dairy"]({bb});
  nwr["shop"~"^(dairy|cheese|eggs|honey)$"]["farm"="yes"]({bb});
);
out center tags;
"""


def fetch_overpass(query: str) -> Dict[str, Any]:
    encoded = urllib.parse.urlencode({"data": query}).encode("utf-8")
    last_error: Optional[Exception] = None

    for mirror in OVERPASS_MIRRORS:
        for attempt in range(1, 3):
            try:
                req = urllib.request.Request(
                    mirror,
                    data=encoded,
                    headers={
                        "User-Agent": USER_AGENT,
                        "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
                    },
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=110) as resp:
                    raw = resp.read().decode("utf-8")
                    return json.loads(raw)
            except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError, json.JSONDecodeError) as exc:
                last_error = exc
                wait_sec = 5 * attempt
                print(f"  [!] Ошибка {mirror} (попытка {attempt}): {exc}. Пауза {wait_sec}с...", file=sys.stderr)
                time.sleep(wait_sec)

    raise RuntimeError(f"Не удалось получить ответ ни от одного зеркала Overpass API: {last_error}")


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.atan2(math.sqrt(a), math.sqrt(1 - a))


def normalize_website(url: Optional[str]) -> Optional[str]:
    if not url:
        return None
    u = url.strip()
    if not u:
        return None
    if not re.match(r"^https?://", u, re.IGNORECASE):
        u = "https://" + u
    return u


def is_noise_element(tags: Dict[str, str]) -> Optional[str]:
    name = tags.get("name", "")
    if name and SUPERMARKET_BLOCKLIST.search(name):
        return "supermarket_chain"

    if tags.get("industrial") in {"factory", "warehouse", "logistics"}:
        return "industrial_facility"

    if tags.get("disused:shop") or tags.get("abandoned:shop") or tags.get("disused:amenity"):
        return "disused"

    # Проверка автоматов: отсекаем сигареты/снеки/кофе, если нет фермерского товара
    if tags.get("amenity") == "vending_machine" and tags.get("shop") != "farm":
        vending_raw = tags.get("vending", "").lower()
        tokens = {t.strip() for t in re.split(r"[;,\s]+", vending_raw) if t.strip()}
        has_farm_token = bool(tokens & FARM_VENDING_KEYWORDS)
        has_blocked_only = bool(tokens) and tokens.issubset(VENDING_BLOCK_VALUES)
        if has_blocked_only or (not has_farm_token):
            return "non_farm_vending"

        # Автомат просто с тегом vending=food часто оказывается снековым у вокзала — проверяем признаки
        if tokens == {"food"} or tokens.issubset({"food", "drinks", "sweets", "coffee"}):
            text_blob = " ".join([
                tags.get("name", ""),
                tags.get("description", ""),
                tags.get("operator", ""),
                tags.get("produce", ""),
                tags.get("product", ""),
                tags.get("food", ""),
                tags.get("brand", ""),
            ]).lower()
            farm_cues = re.search(
                r"(hof|farm|bauer|boer|land|regiomat|milch|melk|eier|egg|käse|kaas|"
                r"kartoffel|aardappel|fleisch|vlees|wurst|honig|honing|obst|fruit|bio|direkt)",
                text_blob,
            )
            if not farm_cues:
                return "generic_snack_vending"

    return None


def extract_categories(tags: Dict[str, str]) -> List[str]:
    cats: Set[str] = set()
    shop = tags.get("shop", "").lower()
    craft = tags.get("craft", "").lower()
    amenity = tags.get("amenity", "").lower()
    oh = tags.get("opening_hours", "")
    name_desc = f"{tags.get('name', '')} {tags.get('description', '')}"

    if shop in {"farm", "dairy", "cheese", "eggs", "honey"} or tags.get("farm_shop") == "yes" or craft == "beekeeper":
        cats.add("farm_shop")

    if craft in {"distillery", "brewery", "winery", "cheese", "cider", "bakery"} or tags.get("microbrewery") == "yes":
        cats.add("producer")

    if (
        amenity == "vending_machine"
        or tags.get("vending_machine") == "yes"
        or tags.get("self_service") == "only"
        or "24/7" in oh
        or AUTO_NAME_HINTS.search(name_desc)
    ):
        cats.add("vending_247")

    if not cats:
        cats.add("farm_shop")

    order = ["farm_shop", "producer", "vending_247"]
    return [c for c in order if c in cats]


def extract_products(tags: Dict[str, str]) -> Tuple[List[str], List[str]]:
    fields = [
        tags.get("produce", ""),
        tags.get("product", ""),
        tags.get("food", ""),
        tags.get("vending", ""),
        tags.get("drink", ""),
        tags.get("craft", ""),
        tags.get("shop", ""),
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("note", ""),
    ]
    blob = " ; ".join(f for f in fields if f)

    l1: Set[str] = set()
    l2: Set[str] = set()

    for pattern, cat_l1, cat_l2 in PRODUCT_KEYWORDS:
        if pattern.search(blob):
            l1.add(cat_l1)
            l2.add(cat_l2)

    # Убираем общие заглушки, если нашлись конкретные товары в той же группе
    if "meat_general" in l2 and len(l2 & {"beef", "pork", "poultry", "game", "sausages", "bbq_meat"}) > 0:
        l2.discard("meat_general")
    if "dairy_general" in l2 and len(l2 & {"raw_milk", "milk", "cheese", "butter", "yogurt", "eggs", "ice_cream"}) > 0:
        l2.discard("dairy_general")

    l1_order = ["meat", "dairy_eggs", "produce", "bakery", "honey_pantry", "drinks"]
    return [x for x in l1_order if x in l1], sorted(l2)


def extract_payments(tags: Dict[str, str]) -> List[str]:
    pays: Set[str] = set()
    yes_vals = {"yes", "only"}

    if any(tags.get(k) in yes_vals for k in ("payment:cash", "payment:coins", "payment:notes")):
        pays.add("cash")

    card_keys = (
        "payment:cards", "payment:debit_cards", "payment:credit_cards",
        "payment:contactless", "payment:girocard", "payment:maestro",
        "payment:visa", "payment:mastercard", "payment:pin", "payment:v_pay",
    )
    if any(tags.get(k) in yes_vals for k in card_keys):
        pays.add("card")

    mobile_keys = (
        "payment:paypal", "payment:tikkie", "payment:qr_code",
        "payment:apple_pay", "payment:google_pay", "payment:twint", "payment:wero",
    )
    if any(tags.get(k) in yes_vals for k in mobile_keys):
        pays.add("mobile")

    text_blob = f"{tags.get('description', '')} {tags.get('note', '')} {tags.get('payment:notes', '')}"
    if tags.get("payment:honesty_box") in yes_vals or HONESTY_BOX_HINTS.search(text_blob):
        pays.add("honesty_box")

    order = ["cash", "card", "honesty_box", "mobile"]
    return [p for p in order if p in pays]


def build_address(tags: Dict[str, str], default_country: str) -> Dict[str, Optional[str]]:
    street = tags.get("addr:street", "").strip()
    hn = tags.get("addr:housenumber", "").strip()
    postcode = tags.get("addr:postcode", "").strip()
    city = (tags.get("addr:city") or tags.get("addr:town") or tags.get("addr:village") or tags.get("addr:hamlet") or "").strip()
    country = (tags.get("addr:country") or default_country or "").strip().upper()

    line1 = f"{street} {hn}".strip() if street else ""
    line2 = f"{postcode} {city}".strip()
    formatted = ", ".join(p for p in (line1, line2) if p) or None

    return {
        "formatted": formatted,
        "city": city or None,
        "postcode": postcode or None,
        "country": country or None,
    }


def make_fallback_name(categories: List[str], products_l2: List[str], city: Optional[str]) -> str:
    if "vending_247" in categories:
        if "raw_milk" in products_l2 or "milk" in products_l2:
            base = "Milk Vending Machine"
        elif "eggs" in products_l2:
            base = "Egg Vending Machine"
        elif "potatoes" in products_l2:
            base = "Potato Vending Machine"
        elif "meat" in products_l2 or "sausages" in products_l2 or "bbq_meat" in products_l2:
            base = "Farm Meat Vending Machine"
        else:
            base = "Farm Vending Machine"
    elif "producer" in categories:
        base = "Local Craft Producer"
    else:
        base = "Farm Shop"

    return f"{base} ({city})" if city else base


def parse_osm_element(el: Dict[str, Any], region: Dict[str, Any], now_iso: str) -> Tuple[Optional[Dict[str, Any]], Optional[Dict[str, Any]]]:
    tags = el.get("tags") or {}
    noise_reason = is_noise_element(tags)
    if noise_reason:
        return None, None

    lat = el.get("lat")
    lon = el.get("lon")
    if lat is None or lon is None:
        center = el.get("center") or {}
        lat = center.get("lat")
        lon = center.get("lon")
    if lat is None or lon is None:
        return None, None

    osm_type = el.get("type", "node")
    osm_id = el.get("id")
    point_id = f"osm-{osm_type}-{osm_id}"

    raw_name = (tags.get("name") or tags.get("operator") or "").strip()
    has_real_name = bool(raw_name)

    categories = extract_categories(tags)
    products_l1, products_l2 = extract_products(tags)
    payments = extract_payments(tags)
    address = build_address(tags, region.get("country", ""))

    oh = (tags.get("opening_hours") or "").strip() or None
    is_24_7 = bool((oh and "24/7" in oh) or (tags.get("amenity") == "vending_machine" and oh is None))
    has_self_service = bool(
        "vending_247" in categories
        or tags.get("self_service") in {"yes", "only"}
        or tags.get("amenity") == "vending_machine"
    )
    seasonal = bool(tags.get("seasonal") == "yes" or (oh and SEASONAL_OH_PATTERN.search(oh)))

    # Раздельный график для магазина и зоны самообслуживания (подсмотрено на разведке)
    shop_hours = oh if ("farm_shop" in categories or "producer" in categories) else None
    ss_hours = None
    if has_self_service:
        if oh and ("24/7" in oh or tags.get("amenity") == "vending_machine"):
            ss_hours = oh
        elif is_24_7:
            ss_hours = "24/7"

    website = normalize_website(tags.get("website") or tags.get("contact:website") or tags.get("url"))
    phone = (tags.get("phone") or tags.get("contact:phone") or "").strip() or None
    email = (tags.get("email") or tags.get("contact:email") or "").strip() or None

    notes_parts = [tags.get("description", "").strip(), tags.get("note", "").strip()]
    notes = " | ".join(p for p in notes_parts if p)[:400] or None

    amenities = {
        "tasting": tags.get("tasting") == "yes" or bool(re.search(r"(tasting|verkostung|proeverij|dégustation)", notes or "", re.I)),
        "tours": tags.get("guided_tours") == "yes" or bool(re.search(r"(führung|rondleiding|tour|besichtigung)", notes or "", re.I)),
        "parking": tags.get("parking") not in {None, "no"},
    }

    # Оценка полноты карточки (0..100)
    completeness = 0
    if has_real_name:
        completeness += 25
    if products_l1:
        completeness += 20
    if oh or is_24_7:
        completeness += 20
    if address["formatted"]:
        completeness += 15
    if payments:
        completeness += 10
    if website or phone:
        completeness += 10

    point = {
        "id": point_id,
        "osm_url": f"https://www.openstreetmap.org/{osm_type}/{osm_id}",
        "name": raw_name if has_real_name else make_fallback_name(categories, products_l2, address["city"]),
        "name_is_generated": not has_real_name,
        "lat": round(float(lat), 6),
        "lon": round(float(lon), 6),
        "region_id": region["id"],
        "country": address["country"] or region.get("country"),
        "categories": categories,
        "products_l1": products_l1,
        "products_l2": products_l2,
        "hours": {
            "shop": shop_hours,
            "self_service": ss_hours,
            "raw": oh,
        },
        "is_24_7": is_24_7,
        "has_self_service": has_self_service,
        "seasonal": seasonal,
        "payments": payments,
        "amenities": amenities,
        "address": address,
        "contacts": {
            "website": website,
            "phone": phone,
            "email": email,
        },
        "notes": notes,
        "completeness": completeness,
        "source": "osm",
        "status": "active",
        "updated_at": now_iso,
    }

    # Карантин: нет реального названия И нет распознанной продукции
    if not has_real_name and not products_l1:
        point["status"] = "quarantine"
        point["quarantine_reason"] = "no_name_and_no_products"
        return None, point

    return point, None


def deduplicate_points(points: List[Dict[str, Any]], radius_m: float = 35.0) -> List[Dict[str, Any]]:
    # Сначала ставим более заполненные карточки, чтобы они побеждали при склейке
    sorted_pts = sorted(points, key=lambda p: (p.get("source") != "osm", p.get("completeness", 0)), reverse=True)
    kept: List[Dict[str, Any]] = []

    for pt in sorted_pts:
        duplicate = False
        for existing in kept:
            if abs(pt["lat"] - existing["lat"]) > 0.001 or abs(pt["lon"] - existing["lon"]) > 0.0015:
                continue
            dist = haversine_m(pt["lat"], pt["lon"], existing["lat"], existing["lon"])
            if dist <= radius_m:
                same_name = pt["name"].lower() == existing["name"].lower()
                same_cat = bool(set(pt["categories"]) & set(existing["categories"]))
                if same_name or same_cat:
                    # Дообогащаем существующую точку недостающими категориями и тегами
                    existing["categories"] = sorted(set(existing["categories"]) | set(pt["categories"]))
                    existing["products_l1"] = sorted(set(existing["products_l1"]) | set(pt["products_l1"]))
                    existing["products_l2"] = sorted(set(existing["products_l2"]) | set(pt["products_l2"]))
                    existing["payments"] = sorted(set(existing["payments"]) | set(pt["payments"]))
                    if pt["is_24_7"]:
                        existing["is_24_7"] = True
                    if pt["has_self_service"]:
                        existing["has_self_service"] = True
                    duplicate = True
                    break
        if not duplicate:
            kept.append(pt)

    return kept


def load_manual_points() -> List[Dict[str, Any]]:
    if not MANUAL_FILE.exists():
        return []
    try:
        data = json.loads(MANUAL_FILE.read_text(encoding="utf-8"))
        return data.get("points", [])
    except Exception as exc:
        print(f"[!] Не удалось прочитать {MANUAL_FILE}: {exc}", file=sys.stderr)
        return []


def point_in_bbox(lat: float, lon: float, bbox: List[float]) -> bool:
    s, w, n, e = bbox
    return s <= lat <= n and w <= lon <= e


def merge_with_manual(auto_points: List[Dict[str, Any]], manual_points: List[Dict[str, Any]], region: Dict[str, Any], now_iso: str) -> List[Dict[str, Any]]:
    region_manual = [
        p for p in manual_points
        if p.get("region_id") == region["id"] or point_in_bbox(float(p["lat"]), float(p["lon"]), region["bbox"])
    ]
    merged = [dict(p) for p in auto_points]

    for mp in region_manual:
        matched_idx = None
        for idx, ap in enumerate(merged):
            if haversine_m(float(mp["lat"]), float(mp["lon"]), ap["lat"], ap["lon"]) <= 45.0:
                matched_idx = idx
                break

        enriched = dict(merged[matched_idx]) if matched_idx is not None else {}
        for k, v in mp.items():
            if v is not None and v != [] and v != "":
                enriched[k] = v
        enriched["region_id"] = region["id"]
        enriched["source"] = "manual_verified" if matched_idx is not None else "manual"
        enriched["updated_at"] = mp.get("updated_at") or now_iso
        enriched["completeness"] = max(enriched.get("completeness", 0), 85)

        if matched_idx is not None:
            merged[matched_idx] = enriched
        else:
            merged.append(enriched)

    return merged


def write_report(stats_rows: List[Dict[str, Any]], total_unique: int, now_iso: str) -> None:
    lines = [
        "# RootFaro — Отчёт по сбору базы",
        "",
        f"**Последнее обновление (UTC):** `{now_iso}`",
        f"**Всего уникальных активных точек (после склейки границ):** **{total_unique}**",
        "",
        "| Регион | Активных | Фермы | Производства | 24/7 и автоматы | Ср. полнота | В карантине |",
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]

    for row in stats_rows:
        lines.append(
            f"| {row['name']} (`{row['id']}`) | **{row['active']}** | "
            f"{row['farm_shop']} | {row['producer']} | {row['vending_247']} | "
            f"{row['avg_completeness']}% | {row['quarantine']} |"
        )

    lines.extend([
        "",
        "### Как читать цифры",
        "- Одна точка может одновременно входить в **Фермы** и **24/7 и автоматы** (например, если у фермерского магазина на входе стоит круглосуточный автомат).",
        "- **В карантине** — объекты OSM без названия и без указанной продукции (сохраняются отдельно в `data/quarantine/`, на основную карту не попадают).",
        "- **Ср. полнота** — оценка от 0 до 100% (название, продукция, график, адрес, способы оплаты, сайт/телефон).",
        "",
        "_Источник данных: OpenStreetMap (ODbL) + ручной слой `data/manual/points.json`._",
        "",
    ])

    REPORT_FILE.write_text("\n".join(lines), encoding="utf-8")


def process_region_elements(elements: List[Dict[str, Any]], region: Dict[str, Any], manual_points: List[Dict[str, Any]], now_iso: str) -> Dict[str, Any]:
    auto_points: List[Dict[str, Any]] = []
    quarantine_points: List[Dict[str, Any]] = []

    for el in elements:
        pt, q_pt = parse_osm_element(el, region, now_iso)
        if pt:
            auto_points.append(pt)
        elif q_pt:
            quarantine_points.append(q_pt)

    auto_points = deduplicate_points(auto_points, radius_m=35.0)
    merged_points = merge_with_manual(auto_points, manual_points, region, now_iso)

    AUTO_DIR.mkdir(parents=True, exist_ok=True)
    MERGED_DIR.mkdir(parents=True, exist_ok=True)
    QUARANTINE_DIR.mkdir(parents=True, exist_ok=True)

    (AUTO_DIR / f"{region['id']}.json").write_text(
        json.dumps({"region": region, "updated_at": now_iso, "count": len(auto_points), "points": auto_points}, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )
    (QUARANTINE_DIR / f"{region['id']}.json").write_text(
        json.dumps({"region": region, "updated_at": now_iso, "count": len(quarantine_points), "points": quarantine_points}, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )
    (MERGED_DIR / f"{region['id']}.json").write_text(
        json.dumps({"region": region, "updated_at": now_iso, "count": len(merged_points), "points": merged_points}, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )

    avg_comp = round(sum(p.get("completeness", 0) for p in merged_points) / len(merged_points)) if merged_points else 0
    return {
        "id": region["id"],
        "name": region["name"],
        "country": region["country"],
        "active": len(merged_points),
        "farm_shop": sum(1 for p in merged_points if "farm_shop" in p["categories"]),
        "producer": sum(1 for p in merged_points if "producer" in p["categories"]),
        "vending_247": sum(1 for p in merged_points if "vending_247" in p["categories"]),
        "avg_completeness": avg_comp,
        "quarantine": len(quarantine_points),
        "points": merged_points,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="RootFaro OSM Data Collector")
    parser.add_argument("--region", type=str, default="", help="ID конкретного региона (если пусто — все включённые)")
    args = parser.parse_args()

    config = json.loads(REGIONS_FILE.read_text(encoding="utf-8"))
    all_regions = config.get("regions", [])

    if args.region.strip():
        target_regions = [r for r in all_regions if r["id"] == args.region.strip()]
        if not target_regions:
            print(f"[!] Регион '{args.region}' не найден в regions.json", file=sys.stderr)
            return 1
    else:
        target_regions = [r for r in all_regions if r.get("enabled")]

    if not target_regions:
        print("[!] Нет включённых регионов в regions.json", file=sys.stderr)
        return 1

    now_iso = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    manual_points = load_manual_points()
    stats_rows: List[Dict[str, Any]] = []
    combined_points: List[Dict[str, Any]] = []

    for idx, region in enumerate(target_regions):
        print(f"=== [{idx + 1}/{len(target_regions)}] Сбор: {region['name']} ({region['id']}) ===")
        query = build_overpass_query(region["bbox"])
        payload = fetch_overpass(query)
        elements = payload.get("elements", [])
        print(f"  Получено сырых объектов из OSM: {len(elements)}")

        result = process_region_elements(elements, region, manual_points, now_iso)
        print(
            f"  Активных: {result['active']} "
            f"(фермы: {result['farm_shop']}, производства: {result['producer']}, 24/7: {result['vending_247']}) | "
            f"Карантин: {result['quarantine']}"
        )

        combined_points.extend(result["points"])
        stats_rows.append({k: v for k, v in result.items() if k != "points"})

        if idx < len(target_regions) - 1:
            time.sleep(4)

    # Если запускали один регион — подгружаем уже существующие merged-файлы остальных регионов для общего индекса
    if args.region.strip() and MERGED_DIR.exists():
        run_ids = {r["id"] for r in target_regions}
        for path in sorted(MERGED_DIR.glob("*.json")):
            rid = path.stem
            if rid in run_ids:
                continue
            try:
                old = json.loads(path.read_text(encoding="utf-8"))
                pts = old.get("points", [])
                reg = old.get("region", {"id": rid, "name": rid, "country": ""})
                combined_points.extend(pts)
                avg_comp = round(sum(p.get("completeness", 0) for p in pts) / len(pts)) if pts else 0
                stats_rows.append({
                    "id": rid,
                    "name": reg.get("name", rid),
                    "country": reg.get("country", ""),
                    "active": len(pts),
                    "farm_shop": sum(1 for p in pts if "farm_shop" in p["categories"]),
                    "producer": sum(1 for p in pts if "producer" in p["categories"]),
                    "vending_247": sum(1 for p in pts if "vending_247" in p["categories"]),
                    "avg_completeness": avg_comp,
                    "quarantine": 0,
                })
            except Exception:
                pass

    unique_all = deduplicate_points(combined_points, radius_m=35.0)

    (DATA_DIR / "all_points.json").write_text(
        json.dumps({"schema_version": "1.0", "updated_at": now_iso, "count": len(unique_all), "points": unique_all}, ensure_ascii=False),
        encoding="utf-8",
    )

    index_payload = {
        "schema_version": "1.0",
        "updated_at": now_iso,
        "total_unique_points": len(unique_all),
        "regions": stats_rows,
    }
    (DATA_DIR / "index.json").write_text(
        json.dumps(index_payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )

    write_report(stats_rows, len(unique_all), now_iso)
    print(f"\nГотово! Всего уникальных точек: {len(unique_all)}. Отчёт сохранён в REPORT.md")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
