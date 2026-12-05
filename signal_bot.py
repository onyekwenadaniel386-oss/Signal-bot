#!/usr/bin/env python3
"""
SMC day-level reversal SIGNAL bot (alert mode) - v1

Every run it reads closed 15-minute candles, finds a sweep of the previous day's
high/low followed by a change of character (CHoCH), scores the setup, and sends a
Telegram alert with entry, stop, targets and lot size. You place the trade by hand.

All numbers are starting values from the strategy spec, not tuned results.
Standard library only, so there is nothing to install.
"""
import csv
import json
import math
import os
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

# ---------------------------------------------------------------- settings
# Twelve Data symbol -> short name, contract value per 1.0 price move per 1 lot
SYMBOLS = {
    "EUR/USD": {"name": "EURUSD", "contract": 100000, "dp": 5},
    "USD/JPY": {"name": "USDJPY", "contract": 100000, "dp": 3},   # converted to USD below
    "XAU/USD": {"name": "XAUUSD", "contract": 100, "dp": 2},
    # BTC contract size depends on the broker. 1 = one lot is 1 BTC. CHECK this in MT5
    # (Market Watch > BTCUSD > right click > Specification > Contract size).
    "BTC/USD": {"name": "BTCUSD", "contract": float(os.environ.get("BTC_CONTRACT") or 1), "dp": 2},
}
CURRENCIES = {"EURUSD": ["EUR", "USD"], "USDJPY": ["USD", "JPY"], "XAUUSD": ["USD"], "BTCUSD": ["USD"]}

EQUITY = float(os.environ.get("ACCOUNT_EQUITY") or 1100)
RISK_NORMAL = 0.010      # score 60-79
RISK_APLUS = 0.015       # score 80+
MIN_SCORE = 60
APLUS_SCORE = 80
SCORE_CAP = 90
MAX_SIGNALS_PER_DAY = 2
MIN_RR = 1.5

SWEEP_BUF = 0.10         # x ATR beyond the level to count as a sweep
CHOCH_WINDOW = 8         # candles after the sweep
DISP_MULT = 1.5          # displacement body vs average body
FVG_MIN = 0.15           # x ATR
EQ_TOL = 0.25            # x ATR, confluence tolerance
PIVOT_K = 3
STATE_FILE = "state.json"
LOG_FILE = "signals_log.csv"
NEWS_URL = "https://nfs.faireconomy.media/ff_calendar_thisweek.json"


# ---------------------------------------------------------------- helpers
def http_json(url, data=None, timeout=30):
    req = urllib.request.Request(url, data=data)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode())


def get_bars(symbol, key):
    q = urllib.parse.urlencode({"symbol": symbol, "interval": "15min", "outputsize": "320",
                                "timezone": "UTC", "apikey": key})
    d = http_json("https://api.twelvedata.com/time_series?" + q)
    if d.get("status") == "error" or "values" not in d:
        raise RuntimeError(d.get("message", "bad response"))
    bars = []
    for v in reversed(d["values"]):                      # API returns newest first
        t = datetime.strptime(v["datetime"][:19], "%Y-%m-%d %H:%M:%S").replace(tzinfo=timezone.utc)
        bars.append({"t": t, "o": float(v["open"]), "h": float(v["high"]),
                     "l": float(v["low"]), "c": float(v["close"])})
    now = datetime.now(timezone.utc)
    return [b for b in bars if b["t"] + timedelta(minutes=15) <= now]   # closed candles only


def mirror(bars):
    """Flip prices so a BUY setup can be analysed with the SELL logic."""
    return [{"t": b["t"], "o": -b["o"], "h": -b["l"], "l": -b["h"], "c": -b["c"]} for b in bars]


def atr(bars, n=14):
    trs = []
    for i in range(1, len(bars)):
        b, p = bars[i], bars[i - 1]
        trs.append(max(b["h"] - b["l"], abs(b["h"] - p["c"]), abs(b["l"] - p["c"])))
    return sum(trs[-n:]) / max(1, min(n, len(trs)))


def pivot_lows(bars, lo, hi, k=PIVOT_K):
    out = []
    for i in range(max(lo, k), min(hi, len(bars) - k)):
        if all(bars[i]["l"] < bars[j]["l"] for j in range(i - k, i + k + 1) if j != i):
            out.append(i)
    return out


def pivot_highs(bars, lo, hi, k=PIVOT_K):
    out = []
    for i in range(max(lo, k), min(hi, len(bars) - k)):
        if all(bars[i]["h"] > bars[j]["h"] for j in range(i - k, i + k + 1) if j != i):
            out.append(i)
    return out


def prev_day_levels(bars):
    today = bars[-1]["t"].date()
    by_day = {}
    for b in bars:
        by_day.setdefault(b["t"].date(), []).append(b)
    days = sorted(d for d, v in by_day.items() if d < today and len(v) >= 20)
    if not days:
        return None
    v = by_day[days[-1]]
    return max(b["h"] for b in v), min(b["l"] for b in v)


# ---------------------------------------------------------------- SMC logic
def find_sell(bars, pdh, pdl, a):
    """Sweep of previous-day high -> bearish CHoCH -> entry in the FVG / order block.
    Returns a dict of prices (in the orientation of `bars`) or None."""
    n = len(bars)
    today = bars[-1]["t"].date()
    first_today = next((i for i, b in enumerate(bars) if b["t"].date() == today), None)
    if first_today is None or n < 40:
        return None
    buf = SWEEP_BUF * a
    mid = (pdh + pdl) / 2

    sweeps = [i for i in range(first_today, n)
              if bars[i]["h"] >= pdh + buf
              and (bars[i]["c"] < pdh or (i + 1 < n and bars[i + 1]["c"] < pdh))]
    for s in reversed(sweeps):
        end = min(s + CHOCH_WINDOW, n - 1)
        h_idx = max(range(s, end + 1), key=lambda i: bars[i]["h"])
        sweep_high = bars[h_idx]["h"]
        if h_idx + 1 < n and max(b["h"] for b in bars[h_idx + 1:]) > sweep_high:
            continue                                   # price made a new high later: sweep not clean

        # last swing low before the sweep high
        lows = pivot_lows(bars[: h_idx + 1], max(0, h_idx - 96), h_idx + 1)
        if not lows:
            continue
        swing_low = bars[lows[-1]]["l"]

        # CHoCH: first close below that swing low, inside the window
        c = next((i for i in range(h_idx + 1, end + 1) if bars[i]["c"] < swing_low), None)
        if c is None or c < 21:
            continue
        cb = bars[c]
        body = abs(cb["c"] - cb["o"])
        avg_body = sum(abs(b["c"] - b["o"]) for b in bars[c - 20:c]) / 20
        rng = cb["h"] - cb["l"]
        if not (cb["c"] < cb["o"] and avg_body > 0 and body >= DISP_MULT * avg_body
                and rng > 0 and (cb["c"] - cb["l"]) / rng <= 0.25):
            continue
        strong_disp = body >= 2 * avg_body

        # zones left by the displacement
        fvg = None
        if c + 1 < n and bars[c - 1]["l"] - bars[c + 1]["h"] >= FVG_MIN * a:
            fvg = (bars[c + 1]["h"], bars[c - 1]["l"])             # (low, high)
        ob = None
        for j in range(c - 1, max(c - 7, 0), -1):
            if bars[j]["c"] > bars[j]["o"]:                        # last up candle
                ob = (bars[j]["o"], bars[j]["c"])
                break
        if ob and any(b["c"] > ob[1] for b in bars[c + 1:]):
            ob = None                                              # mitigated / invalid
        if not fvg and not ob:
            continue
        overlap = None
        if fvg and ob:
            lo_, hi_ = max(fvg[0], ob[0]), min(fvg[1], ob[1])
            if lo_ < hi_:
                overlap = (lo_, hi_)
        zone = overlap or fvg or ob
        entry = (zone[0] + zone[1]) / 2
        if entry < mid:
            continue                                               # must sell from premium
        if any(b["h"] >= entry for b in bars[c + 1:]):
            continue                                               # already filled / stale
        stop = sweep_high + buf
        risk = stop - entry
        if risk <= 0:
            continue

        # targets
        cands = [mid] if mid < entry else []
        piv = [bars[i]["l"] for i in pivot_lows(bars, max(0, n - 96), n)
               if bars[i]["l"] < entry and min(b["l"] for b in bars[i + 1:]) >= bars[i]["l"]]
        cands += piv
        if not cands:
            continue
        tp1 = max(cands)
        rr1 = (entry - tp1) / risk
        if rr1 < MIN_RR:
            continue
        tp2 = max(pdl, entry - 4 * risk)
        if tp2 >= tp1:
            tp2 = tp1

        # confluence: equal highs / Asian high near the level, formed today before the sweep
        conf = False
        today_piv = [bars[i]["h"] for i in pivot_highs(bars, first_today, s)]
        asian = [b["h"] for b in bars[first_today:s] if b["t"].hour < 7]
        for lvl in today_piv + ([max(asian)] if asian else []):
            if abs(lvl - pdh) <= EQ_TOL * a:
                conf = True

        score = 20 + 10 + 10                                       # sweep + CHoCH + premium
        notes = ["swept previous-day high", "M15 CHoCH", "entry in premium"]
        if strong_disp:
            score += 5
            notes.append("strong displacement")
        if conf:
            score += 10
            notes.append("equal highs / Asian high at the level")
        if overlap:
            score += 10
            notes.append("FVG + order block overlap")
        elif fvg or ob:
            score += 5
            notes.append("FVG" if fvg else "order block")
        if rr1 >= 2:
            score += 10
        else:
            score += 5
        notes.append("RR to TP1 %.1f" % rr1)
        return {"entry": entry, "stop": stop, "tp1": tp1, "tp2": tp2, "rr1": rr1,
                "score": score, "notes": notes, "level": pdh, "sweep_ext": sweep_high,
                "bar_time": bars[c]["t"]}
    return None


def analyse(bars):
    lv = prev_day_levels(bars)
    if not lv:
        return None
    pdh, pdl = lv
    a = atr(bars)
    best = None
    sell = find_sell(bars, pdh, pdl, a)
    if sell:
        sell["side"] = "SELL"
        best = sell
    m = mirror(bars)
    buy = find_sell(m, -pdl, -pdh, a)
    if buy:
        for k in ("entry", "stop", "tp1", "tp2", "level", "sweep_ext"):
            buy[k] = -buy[k]
        buy["side"] = "BUY"
        buy["notes"][0] = "swept previous-day low"
        buy["notes"][2] = "entry in discount"
        buy["notes"] = [x.replace("high", "low") if "equal" in x else x for x in buy["notes"]]
        if not best or buy["score"] > best["score"]:
            best = buy
    if best:
        best["pdh"], best["pdl"], best["atr"] = pdh, pdl, a
    return best


# ---------------------------------------------------------------- news
def load_news(state):
    c = state.get("news")
    if c and time.time() - c["ts"] < 3 * 3600:
        return c["events"]
    try:
        d = http_json(NEWS_URL)
        ev = []
        for e in d:
            if e.get("impact") == "High":
                t = datetime.fromisoformat(e["date"]).astimezone(timezone.utc)
                ev.append({"t": t.isoformat(), "ccy": e.get("country"), "title": e.get("title")})
        state["news"] = {"ts": time.time(), "events": ev}
        return ev
    except Exception as ex:
        print("news feed failed:", ex)
        return c["events"] if c else None


def news_near(events, name, now):
    for e in events:
        if e["ccy"] in CURRENCIES[name]:
            t = datetime.fromisoformat(e["t"])
            if now - timedelta(minutes=5) <= t <= now + timedelta(minutes=60):
                return e
    return None


# ---------------------------------------------------------------- sizing + messages
def lot_size(name, contract, entry, stop, risk_pct):
    dist = abs(entry - stop)
    per_unit = contract / entry if name == "USDJPY" else contract     # USD per 1.0 move per lot
    raw = EQUITY * risk_pct / (dist * per_unit)
    lots = math.floor(raw * 100) / 100
    if lots < 0.01:
        if 0.01 * dist * per_unit > EQUITY * 0.015:
            return None, 0.01 * dist * per_unit
        lots = 0.01
    return lots, lots * dist * per_unit


def build_message(name, dp, sig, lots, risk_usd, risk_pct, news_ok):
    f = lambda x: ("%." + str(dp) + "f") % x
    icon = "🔴" if sig["side"] == "SELL" else "🟢"
    expiry = (datetime.now(timezone.utc) + timedelta(hours=2)).strftime("%H:%M")
    beyond = "above" if sig["side"] == "SELL" else "below"
    tier = "A+ (1.5% risk)" if risk_pct >= RISK_APLUS else "normal (1% risk)"
    lines = [
        "%s %s LIMIT %s   Setup score %d/100 - %s" % (icon, sig["side"], name, sig["score"], tier),
        "",
        "Entry:  %s" % f(sig["entry"]),
        "Stop:   %s" % f(sig["stop"]),
        "TP1:    %s  (close half, move stop to entry)" % f(sig["tp1"]),
        "TP2:    %s" % f(sig["tp2"]),
        "Lot:    about %.2f  (risk about $%.0f on $%.0f)" % (lots, risk_usd, EQUITY),
        "",
        "Why: " + ", ".join(sig["notes"]) + ".",
        "Prev day high %s / low %s" % (f(sig["pdh"]), f(sig["pdl"])),
        "",
        "Cancel the order if price trades %s %s first, or if it is not filled by %s UTC." % (
            beyond, f(sig["stop"]), expiry),
        "Close anything still open by 23:30 UTC.",
        "AI check: not enabled yet.",
    ]
    if not news_ok:
        lines.append("WARNING: news calendar unavailable - check high-impact news yourself.")
    lines.append("")
    lines.append("Score is a checklist rating, not a win probability.")
    return "\n".join(lines)


def tg(token, chat, text):
    data = urllib.parse.urlencode({"chat_id": chat, "text": text}).encode()
    return http_json("https://api.telegram.org/bot%s/sendMessage" % token, data)


# ---------------------------------------------------------------- state
def load_state():
    try:
        with open(STATE_FILE) as fh:
            return json.load(fh)
    except Exception:
        return {}


def save_state(state):
    with open(STATE_FILE, "w") as fh:
        json.dump(state, fh)


def log_signal(now, name, sig, lots, risk_pct):
    new = not os.path.exists(LOG_FILE)
    with open(LOG_FILE, "a", newline="") as fh:
        w = csv.writer(fh)
        if new:
            w.writerow(["time_utc", "market", "side", "score", "risk_pct", "entry", "stop",
                        "tp1", "tp2", "lot", "result"])
        w.writerow([now.strftime("%Y-%m-%d %H:%M"), name, sig["side"], sig["score"], risk_pct,
                    sig["entry"], sig["stop"], sig["tp1"], sig["tp2"], lots, ""])


# ---------------------------------------------------------------- main
def main():
    token = os.environ["TELEGRAM_TOKEN"]
    chat = os.environ["TELEGRAM_CHAT_ID"]
    if os.environ.get("TEST_MODE") == "1":
        tg(token, chat, "✅ Signal bot is connected. Alerts will appear here.")
        print("test message sent")
        return
    key = os.environ["TWELVEDATA_KEY"]

    state = load_state()
    now = datetime.now(timezone.utc)
    today = now.strftime("%Y-%m-%d")
    if state.get("day") != today:
        state["day"], state["sent_today"] = today, []
    events = load_news(state)
    news_ok = events is not None

    for symbol, cfg in SYMBOLS.items():
        name = cfg["name"]
        try:
            if len(state["sent_today"]) >= MAX_SIGNALS_PER_DAY or name in state["sent_today"]:
                continue
            if name in ("EURUSD", "USDJPY") and ("EURUSD" in state["sent_today"]
                                                  or "USDJPY" in state["sent_today"]):
                continue
            bars = get_bars(symbol, key)
            time.sleep(2)                                    # stay under 8 requests/minute
            if len(bars) < 60 or now - bars[-1]["t"] > timedelta(minutes=45):
                print(name, "market closed or no data")
                continue
            sig = analyse(bars)
            if not sig or sig["score"] < MIN_SCORE:
                print(name, "no setup")
                continue
            if news_ok and news_near(events, name, now):
                print(name, "high-impact news nearby, skipped")
                continue
            if news_ok:
                sig["score"] += 5
            sig["score"] = min(sig["score"], SCORE_CAP)
            if sig["score"] < MIN_SCORE:
                continue
            risk_pct = RISK_APLUS if sig["score"] >= APLUS_SCORE else RISK_NORMAL
            lots, risk_usd = lot_size(name, cfg["contract"], sig["entry"], sig["stop"], risk_pct)
            if lots is None:
                print(name, "minimum lot would risk too much, skipped")
                continue
            tg(token, chat, build_message(name, cfg["dp"], sig, lots, risk_usd, risk_pct, news_ok))
            state["sent_today"].append(name)
            log_signal(now, name, sig, lots, risk_pct)
            print(name, "signal sent", sig["side"], sig["score"])
        except Exception as ex:                              # one bad market must not stop the rest
            print(name, "error:", ex)
    save_state(state)


if __name__ == "__main__":
    main()
      
