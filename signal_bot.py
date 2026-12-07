#!/usr/bin/env python3
"""
SMC SIGNAL bot (alert mode) - v2

Two modes (set MODES in GitHub variables; default "swing,intraday"):
  swing    - 4-hour candles, sweeps of the PREVIOUS WEEK high/low, trades held for days
  intraday - 15-minute candles, sweeps of the PREVIOUS DAY high/low, closed same day

When a setup is found it is scored, optionally reviewed by an AI model, and sent to
Telegram with entry, stop, targets and lot size. You place the trade by hand.
Once a day (about 06:00 UTC) it also sends a short status so you know it is alive.

All numbers are starting values, not tuned results. Standard library only.
"""
import csv
import json
import math
import os
import time
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

# ---------------------------------------------------------------- settings
SYMBOLS = {
    "EUR/USD": {"name": "EURUSD", "contract": 100000, "dp": 5, "crypto": False},
    "USD/JPY": {"name": "USDJPY", "contract": 100000, "dp": 3, "crypto": False},
    "XAU/USD": {"name": "XAUUSD", "contract": 100, "dp": 2, "crypto": False},
    # BTC contract size depends on the broker. 1 = one lot is 1 BTC. CHECK this in MT5.
    "BTC/USD": {"name": "BTCUSD", "contract": float(os.environ.get("BTC_CONTRACT") or 1),
                "dp": 2, "crypto": True},
}
CURRENCIES = {"EURUSD": ["EUR", "USD"], "USDJPY": ["USD", "JPY"], "XAUUSD": ["USD"], "BTCUSD": ["USD"]}

MODE_CFG = {
    "intraday": {"interval": "15min", "minutes": 15, "window": 8, "min_prev": 20, "asian": True,
                 "period": lambda t: t.date(), "level": "previous-day"},
    "swing": {"interval": "4h", "minutes": 240, "window": 12, "min_prev": 20, "asian": False,
              "period": lambda t: (t + timedelta(hours=2)).isocalendar()[:2], "level": "previous-week"},
}
MODES = [m.strip() for m in (os.environ.get("MODES") or "swing,intraday").split(",")
         if m.strip() in MODE_CFG]

EQUITY = float(os.environ.get("ACCOUNT_EQUITY") or 1100)
RISK_NORMAL = 0.010      # score 60-79
RISK_APLUS = 0.015       # score 80+
MIN_SCORE = 60
APLUS_SCORE = 80
SCORE_CAP = 90
MAX_INTRADAY_PER_DAY = 2
MAX_SWING_PER_WEEK = 3
MIN_RR = 1.5
MIN_BARS = 60

SWEEP_BUF = 0.10         # x ATR beyond the level to count as a sweep
DISP_MULT = 1.5          # displacement body vs average body
FVG_MIN = 0.15           # x ATR
EQ_TOL = 0.25            # x ATR, confluence tolerance
PIVOT_K = 3
STATE_FILE = "state.json"
LOG_FILE = "signals_log.csv"
NEWS_URL = "https://nfs.faireconomy.media/ff_calendar_thisweek.json"
UA = {"User-Agent": "Mozilla/5.0 (compatible; signal-bot)"}


# ---------------------------------------------------------------- helpers
def http_json(url, data=None, timeout=30, headers=None):
    h = dict(UA)
    if headers:
        h.update(headers)
    req = urllib.request.Request(url, data=data, headers=h)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode())


def weekend_bar(t):
    """Forex / gold are closed from Friday 22:00 to Sunday 22:00 UTC."""
    wd = t.weekday()
    return wd == 5 or (wd == 4 and t.hour >= 22) or (wd == 6 and t.hour < 22)


def get_bars(symbol, key, interval, minutes, crypto):
    q = urllib.parse.urlencode({"symbol": symbol, "interval": interval, "outputsize": "300",
                                "timezone": "UTC", "apikey": key})
    d = http_json("https://api.twelvedata.com/time_series?" + q)
    if d.get("status") == "error" or "values" not in d:
        raise RuntimeError(d.get("message", "bad response"))
    bars = []
    for v in reversed(d["values"]):                      # API returns newest first
        t = datetime.strptime(v["datetime"][:19], "%Y-%m-%d %H:%M:%S").replace(tzinfo=timezone.utc)
        if not crypto and weekend_bar(t):
            continue
        bars.append({"t": t, "o": float(v["open"]), "h": float(v["high"]),
                     "l": float(v["low"]), "c": float(v["close"])})
    now = datetime.now(timezone.utc)
    return [b for b in bars if b["t"] + timedelta(minutes=minutes) <= now]   # closed candles only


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


def prev_levels(bars, cfg):
    """High / low of the previous day (intraday) or previous week (swing)."""
    pk = cfg["period"]
    cur = pk(bars[-1]["t"])
    by = {}
    for b in bars:
        by.setdefault(pk(b["t"]), []).append(b)
    keys = sorted(k for k, v in by.items() if k < cur and len(v) >= cfg["min_prev"])
    if not keys:
        return None
    v = by[keys[-1]]
    return max(b["h"] for b in v), min(b["l"] for b in v)


# ---------------------------------------------------------------- SMC logic
def find_sell(bars, pdh, pdl, a, cfg):
    """Sweep of the previous high -> bearish CHoCH -> entry in the FVG / order block.
    Returns (setup dict or None, reason text when None)."""
    n = len(bars)
    pk = cfg["period"]
    cur = pk(bars[-1]["t"])
    first_cur = next((i for i, b in enumerate(bars) if pk(b["t"]) == cur), None)
    if first_cur is None or n < 40:
        return None, "not enough candles"
    buf = SWEEP_BUF * a
    mid = (pdh + pdl) / 2
    window = cfg["window"]
    best = (0, "price has not swept the previous high yet")

    def note(rank, text):
        nonlocal best
        if rank > best[0]:
            best = (rank, text)

    sweeps = [i for i in range(first_cur, n)
              if bars[i]["h"] >= pdh + buf
              and (bars[i]["c"] < pdh or (i + 1 < n and bars[i + 1]["c"] < pdh))]
    for s in reversed(sweeps):
        end = min(s + window, n - 1)
        h_idx = max(range(s, end + 1), key=lambda i: bars[i]["h"])
        sweep_high = bars[h_idx]["h"]
        if h_idx + 1 < n and max(b["h"] for b in bars[h_idx + 1:]) > sweep_high:
            note(1, "swept the high but price kept rising")
            continue
        lows = pivot_lows(bars[: h_idx + 1], max(0, h_idx - 96), h_idx + 1)
        if not lows:
            note(1, "swept the high, no swing low to break")
            continue
        swing_low = bars[lows[-1]]["l"]
        c = next((i for i in range(h_idx + 1, end + 1) if bars[i]["c"] < swing_low), None)
        if c is None or c < 21:
            note(1, "swept the high, waiting for a break of structure")
            continue
        cb = bars[c]
        body = abs(cb["c"] - cb["o"])
        avg_body = sum(abs(b["c"] - b["o"]) for b in bars[c - 20:c]) / 20
        rng = cb["h"] - cb["l"]
        if not (cb["c"] < cb["o"] and avg_body > 0 and body >= DISP_MULT * avg_body
                and rng > 0 and (cb["c"] - cb["l"]) / rng <= 0.25):
            note(2, "structure broke but the move was too weak")
            continue
        strong_disp = body >= 2 * avg_body

        fvg = None
        if c + 1 < n and bars[c - 1]["l"] - bars[c + 1]["h"] >= FVG_MIN * a:
            fvg = (bars[c + 1]["h"], bars[c - 1]["l"])
        ob = None
        for j in range(c - 1, max(c - 7, 0), -1):
            if bars[j]["c"] > bars[j]["o"]:
                ob = (bars[j]["o"], bars[j]["c"])
                break
        if ob and any(b["c"] > ob[1] for b in bars[c + 1:]):
            ob = None
        if not fvg and not ob:
            note(3, "break of structure but no entry zone")
            continue
        overlap = None
        if fvg and ob:
            lo_, hi_ = max(fvg[0], ob[0]), min(fvg[1], ob[1])
            if lo_ < hi_:
                overlap = (lo_, hi_)
        zone = overlap or fvg or ob
        entry = (zone[0] + zone[1]) / 2
        if entry < mid:
            note(4, "entry zone is not in premium")
            continue
        if any(b["h"] >= entry for b in bars[c + 1:]):
            note(5, "setup formed but price already passed the entry")
            continue
        stop = sweep_high + buf
        risk = stop - entry
        if risk <= 0:
            continue
        cands = [mid] if mid < entry else []
        cands += [bars[i]["l"] for i in pivot_lows(bars, max(0, n - 96), n)
                  if bars[i]["l"] < entry and min(b["l"] for b in bars[i + 1:]) >= bars[i]["l"]]
        if not cands:
            note(6, "no target below the entry")
            continue
        tp1 = max(cands)
        rr1 = (entry - tp1) / risk
        if rr1 < MIN_RR:
            note(6, "setup found but reward:risk only %.1f" % rr1)
            continue
        tp2 = max(pdl, entry - 4 * risk)
        if tp2 >= tp1:
            tp2 = tp1

        conf = False
        today_piv = [bars[i]["h"] for i in pivot_highs(bars, first_cur, s)]
        extra = []
        if cfg["asian"]:
            asian = [b["h"] for b in bars[first_cur:s] if b["t"].hour < 7]
            extra = [max(asian)] if asian else []
        for lvl in today_piv + extra:
            if abs(lvl - pdh) <= EQ_TOL * a:
                conf = True

        score = 40
        notes = ["swept the previous high", "break of structure", "entry in premium"]
        if strong_disp:
            score += 5
            notes.append("strong displacement")
        if conf:
            score += 10
            notes.append("equal highs at the level")
        if overlap:
            score += 10
            notes.append("FVG + order block overlap")
        elif fvg or ob:
            score += 5
            notes.append("FVG" if fvg else "order block")
        score += 10 if rr1 >= 2 else 5
        notes.append("RR to TP1 %.1f" % rr1)
        return {"entry": entry, "stop": stop, "tp1": tp1, "tp2": tp2, "rr1": rr1,
                "score": score, "notes": notes, "level": pdh, "sweep_ext": sweep_high}, ""
    return None, best[1]


def analyse(bars, cfg):
    """Returns (best setup or None, status text for the log / daily status)."""
    lv = prev_levels(bars, cfg)
    if not lv:
        return None, "no previous-period levels yet", None
    pdh, pdl = lv
    a = atr(bars)
    sell, why_sell = find_sell(bars, pdh, pdl, a, cfg)
    buy, why_buy = find_sell(mirror(bars), -pdl, -pdh, a, cfg)
    for old, new in (("high", "low"), ("rising", "falling"), ("premium", "discount")):
        why_buy = why_buy.replace(old, new)
    best = None
    if sell:
        sell["side"] = "SELL"
        best = sell
    if buy:
        for k in ("entry", "stop", "tp1", "tp2", "level", "sweep_ext"):
            buy[k] = -buy[k]
        buy["side"] = "BUY"
        buy["notes"][0] = "swept the previous low"
        buy["notes"][2] = "entry in discount"
        buy["notes"] = [x.replace("highs", "lows") for x in buy["notes"]]
        if not best or buy["score"] > best["score"]:
            best = buy
    if best:
        best["pdh"], best["pdl"], best["atr"] = pdh, pdl, a
    last = bars[-1]["c"]
    status = "close %.5g | prev high %.5g (%.1f ATR away) | prev low %.5g (%.1f ATR away) | sell: %s | buy: %s" % (
        last, pdh, (pdh - last) / a, pdl, (last - pdl) / a, why_sell or "setup found", why_buy or "setup found")
    return best, status, a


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


def news_near(events, name, now, ahead=60):
    for e in events:
        if e["ccy"] in CURRENCIES[name]:
            t = datetime.fromisoformat(e["t"])
            if now - timedelta(minutes=5) <= t <= now + timedelta(minutes=ahead):
                return e
    return None


def upcoming(events, name, now, hours=48):
    out = []
    for e in events or []:
        if e["ccy"] in CURRENCIES[name]:
            t = datetime.fromisoformat(e["t"])
            if now <= t <= now + timedelta(hours=hours):
                out.append("%s %s %s UTC" % (e["ccy"], e["title"], t.strftime("%a %H:%M")))
    return out[:8]


# ---------------------------------------------------------------- AI review
def ai_review(name, mode, sig, bars, events, now):
    """Optional second opinion from any OpenAI-compatible model (Gemini free tier, Groq, ...).
    Returns (adjustment -20..+20, one-line note) or None when AI is not configured."""
    base = (os.environ.get("AI_BASE_URL") or "").rstrip("/")
    key = os.environ.get("AI_API_KEY")
    if not base or not key:
        return None
    model = os.environ.get("AI_MODEL") or "gemini-flash-latest"
    closes = ", ".join("%.5g" % b["c"] for b in bars[-12:])
    ev = upcoming(events, name, now)
    user = (
        "Market: %s. Style: %s trade (%s candles). Proposed %s limit order.\n"
        "Entry %.5g, stop %.5g, TP1 %.5g, TP2 %.5g. Previous high %.5g, previous low %.5g, ATR %.5g.\n"
        "Rule-based checklist found: %s.\n"
        "Last 12 closes: %s.\n"
        "High-impact events in the next 48h: %s.\n"
        "You cannot browse the web. Use only this data plus general market knowledge; do not invent news."
        % (name, mode, MODE_CFG[mode]["interval"], sig["side"], sig["entry"], sig["stop"], sig["tp1"],
           sig["tp2"], sig["pdh"], sig["pdl"], sig["atr"], "; ".join(sig["notes"]), closes,
           "; ".join(ev) if ev else "none known"))
    system = ("You review trade setups for a retail trader. Be conservative. Reply with ONLY a JSON object: "
              '{"adjust": <integer from -20 to 20>, "note": "<one sentence, max 25 words>"}. '
              "Negative adjust if the setup fights the trend or sits right before a major event; "
              "positive only if the context clearly supports it; 0 if unsure.")
    body = json.dumps({"model": model, "temperature": 0.2, "max_tokens": 1024,
                       "messages": [{"role": "system", "content": system},
                                    {"role": "user", "content": user}]}).encode()
    try:
        d = http_json(base + "/chat/completions", body, timeout=45,
                      headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"})
        text = d["choices"][0]["message"]["content"]
        j = json.loads(text[text.find("{"): text.rfind("}") + 1])
        adj = max(-20, min(20, int(j.get("adjust", 0))))
        return adj, str(j.get("note", ""))[:200]
    except Exception as ex:
        print("AI review failed:", ex)
        return 0, "AI review unavailable"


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


def build_message(name, dp, mode, sig, lots, risk_usd, risk_pct, news_ok, ai):
    f = lambda x: ("%." + str(dp) + "f") % x
    icon = "🔴" if sig["side"] == "SELL" else "🟢"
    beyond = "above" if sig["side"] == "SELL" else "below"
    tier = "A+ (1.5% risk)" if risk_pct >= RISK_APLUS else "normal (1% risk)"
    lines = [
        "%s %s LIMIT %s  [%s]" % (icon, sig["side"], name, mode.upper()),
        "Setup score %d/100 - %s" % (sig["score"], tier),
        "",
        "Entry:  %s" % f(sig["entry"]),
        "Stop:   %s" % f(sig["stop"]),
        "TP1:    %s  (close half, move stop to entry)" % f(sig["tp1"]),
        "TP2:    %s" % f(sig["tp2"]),
        "Lot:    about %.2f  (risk about $%.0f on $%.0f)" % (lots, risk_usd, EQUITY),
        "",
        "Why: " + ", ".join(sig["notes"]) + ".",
        "%s high %s / low %s" % (MODE_CFG[mode]["level"].capitalize(), f(sig["pdh"]), f(sig["pdl"])),
        "",
    ]
    if mode == "swing":
        lines.append("Cancel the order if price trades %s %s first, or if it is not filled within 24 hours." % (
            beyond, f(sig["stop"])))
        lines.append("Swing trade: it stays open for days. Check your prop firm's rules on holding over the weekend and through news.")
    else:
        expiry = (datetime.now(timezone.utc) + timedelta(hours=2)).strftime("%H:%M")
        lines.append("Cancel the order if price trades %s %s first, or if it is not filled by %s UTC." % (
            beyond, f(sig["stop"]), expiry))
        lines.append("Close anything still open by 23:30 UTC.")
    if ai is None:
        lines.append("AI check: not enabled.")
    else:
        lines.append("AI check (%+d): %s" % (ai[0], ai[1]))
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


def log_signal(now, name, mode, sig, lots, risk_pct):
    new = not os.path.exists(LOG_FILE)
    with open(LOG_FILE, "a", newline="") as fh:
        w = csv.writer(fh)
        if new:
            w.writerow(["time_utc", "market", "mode", "side", "score", "risk_pct", "entry", "stop",
                        "tp1", "tp2", "lot", "result"])
        w.writerow([now.strftime("%Y-%m-%d %H:%M"), name, mode, sig["side"], sig["score"], risk_pct,
                    sig["entry"], sig["stop"], sig["tp1"], sig["tp2"], lots, ""])


# ---------------------------------------------------------------- main
def process(mode, symbol, cfg, key, state, events, news_ok, now, token, chat, digest):
    name = cfg["name"]
    mc = MODE_CFG[mode]
    if mode == "intraday":
        sent = state["sent_today"]
        if len(sent) >= MAX_INTRADAY_PER_DAY or name in sent:
            return
        if name in ("EURUSD", "USDJPY") and ("EURUSD" in sent or "USDJPY" in sent):
            return
    else:
        sent = state["sent_week"]
        if len(sent) >= MAX_SWING_PER_WEEK or name in sent:
            return
    bars = get_bars(symbol, key, mc["interval"], mc["minutes"], cfg["crypto"])
    time.sleep(2)                                            # stay under 8 requests/minute
    if len(bars) < MIN_BARS:
        print(name, mode, "not enough data (%d candles)" % len(bars))
        return
    age = now - bars[-1]["t"]
    if age > timedelta(minutes=mc["minutes"] * 3):
        print(name, mode, "market closed (last candle %s UTC)" % bars[-1]["t"].strftime("%a %H:%M"))
        digest.append("%s %s: market closed" % (name, mode))
        return
    sig, status, a = analyse(bars, mc)
    print(name, mode, "last candle", bars[-1]["t"].strftime("%a %H:%M"), "|", status)
    digest.append("%s %s: %s" % (name, mode, status))
    if not sig:
        return
    if news_ok and news_near(events, name, now):
        print(name, mode, "high-impact news nearby, skipped")
        return
    base = sig["score"]
    if news_ok:
        sig["score"] += 5
    ai = ai_review(name, mode, sig, bars, events, now)
    if ai:
        sig["score"] += ai[0]
    sig["score"] = min(sig["score"], SCORE_CAP)
    if sig["score"] < MIN_SCORE:
        print(name, mode, "score %d (checklist %d) below %d, skipped" % (sig["score"], base, MIN_SCORE))
        return
    risk_pct = RISK_APLUS if sig["score"] >= APLUS_SCORE else RISK_NORMAL
    lots, risk_usd = lot_size(name, cfg["contract"], sig["entry"], sig["stop"], risk_pct)
    if lots is None:
        msg = ("ℹ️ %s %s setup found on %s (score %d) but skipped: the stop is too wide for a $%.0f account "
               "- even 0.01 lot would risk about $%.0f." % (sig["side"], mode.upper(), name, sig["score"], EQUITY, risk_usd))
        tg(token, chat, msg)
        sent.append(name)
        return
    tg(token, chat, build_message(name, cfg["dp"], mode, sig, lots, risk_usd, risk_pct, news_ok, ai))
    sent.append(name)
    log_signal(now, name, mode, sig, lots, risk_pct)
    print(name, mode, "signal sent", sig["side"], sig["score"])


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
    wk = "%d-W%02d" % (now + timedelta(hours=2)).isocalendar()[:2]
    if state.get("day") != today:
        state["day"], state["sent_today"] = today, []
    if state.get("week") != wk:
        state["week"], state["sent_week"] = wk, []
    events = load_news(state)
    news_ok = events is not None
    digest = []

    for mode in MODES:
        if mode == "swing" and not (now.hour % 2 == 0 and now.minute < 30):
            print("swing: next check at the next even UTC hour")
            continue
        for symbol, cfg in SYMBOLS.items():
            try:
                process(mode, symbol, cfg, key, state, events, news_ok, now, token, chat, digest)
            except Exception as ex:                          # one bad market must not stop the rest
                print(cfg["name"], mode, "error:", ex)

    if now.hour == 6 and now.minute < 25 and state.get("digest") != today and digest:
        try:
            text = "🗒 Daily status (%s UTC) - no action needed\n\n" % now.strftime("%a %d %b %H:%M")
            text += "\n\n".join(digest)
            tg(token, chat, text[:3900])
            state["digest"] = today
        except Exception as ex:
            print("status message failed:", ex)
    save_state(state)


if __name__ == "__main__":
    main()
