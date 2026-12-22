#!/usr/bin/env python3
"""The state the health view keeps between runs: a cursor per daemon, daily
rollups, and a bounded amount of raw detail.

Three requirements from Kiran shape this, all of them about scale -- tens to
hundreds of projects, every 15 minutes, forever:

  INCREMENTAL. Each daemon has a journal cursor, so a run reads only what has
  arrived since the last one. `journalctl --after-cursor C --show-cursor` both
  resumes and reports where it got to; the cursor is stored per unit and only
  advanced once the lines it covers have been folded in, so a crashed run
  re-reads a little rather than losing a window.

  ROLLED UP. A run folds its new lines into that day's rollup and keeps nothing
  per-request: counts, latency digests and tallies only. A day's rollup is
  therefore the same size whether the project served ten requests or a million.

  BOUNDED. Rollups older than `--keep-days` are dropped on each run, so the
  directory does not grow without end.

Latency is kept as a bounded histogram rather than a list of samples, because a
list is what makes a day's state grow with traffic. The buckets are powers of
two in milliseconds, so p50 and p95 are exact to the bucket and the error is
stated (`bucket_ms`) rather than hidden.
"""
import json
import os
import time

BUCKETS = [1, 2, 4, 8, 16, 32, 64, 125, 250, 500, 1000, 2000, 4000, 8000,
           16000, 32000, 64000, 128000, 256000, 512000, 1024000, 2048000]


def bucket(ms):
    """The index of the first bucket at or above ms (the last one catches the rest)."""
    for i, b in enumerate(BUCKETS):
        if ms <= b:
            return i
    return len(BUCKETS)


def add_sample(hist, ms):
    i = str(bucket(ms))
    hist[i] = hist.get(i, 0) + 1


def hist_pct(hist, q, maximum):
    """Nearest-rank percentile over a histogram: the upper edge of the bucket the
    q-th sample falls in. The overflow bucket has no finite edge, so use
    the observed maximum, also for rollups written by older versions."""
    total = sum(hist.values())
    if not total:
        return None
    want = max(1, int(round(q * total)))
    seen = 0
    for i in sorted((int(k) for k in hist), key=int):
        seen += hist[str(i)]
        if seen >= want:
            return BUCKETS[i] if i < len(BUCKETS) else maximum
    return maximum


class State:
    """One directory holding cursors and per-day rollups."""

    def __init__(self, path):
        self.path = path
        os.makedirs(path, mode=0o700, exist_ok=True)
        os.chmod(path, 0o700)
        self.cursors = self._read("cursors.json", {})

    def _file(self, name):
        return os.path.join(self.path, name)

    def _read(self, name, default):
        try:
            with open(self._file(name), encoding="utf-8") as f:
                return json.load(f)
        except (OSError, ValueError):
            return default

    def _write(self, name, value):
        p = self._file(name)
        tmp = p + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(value, f, indent=1, ensure_ascii=False)
            f.write("\n")
        os.chmod(tmp, 0o600)
        os.replace(tmp, p)                     # a crashed run never leaves half a file

    def cursor(self, unit):
        return self.cursors.get(unit)

    def set_cursor(self, unit, cur):
        """Only after the lines it covers are folded in, so a crash re-reads."""
        if cur:
            self.cursors[unit] = cur
            self._write("cursors.json", self.cursors)

    def rollup(self, project, day):
        return self._read("rollup-%s-%s.json" % (project, day), None) or {
            "project": project, "day": day, "requests": 0,
            "kinds": {}, "refusals": {}, "http_404": 0, "cap_reasons": {},
            "landings": {"committed": 0, "refused": 0},
            "queue": {"hist": {}, "max": 0}, "agents": {},
            "runs": 0, "bucket_ms": "powers of two; percentiles are bucket upper edges",
        }

    def save_rollup(self, r):
        self._write("rollup-%s-%s.json" % (r["project"], r["day"]), r)

    def days(self, keep_days):
        """The rollups still within retention, newest first; older ones removed."""
        cutoff = time.strftime("%Y-%m-%d",
                               time.localtime(time.time() - keep_days * 86400))
        out = []
        for n in sorted(os.listdir(self.path), reverse=True):
            if not (n.startswith("rollup-") and n.endswith(".json")):
                continue
            day = n[:-len(".json")].rsplit("-", 3)
            day = "-".join(day[-3:])
            if day < cutoff:
                try:
                    os.remove(self._file(n))
                except OSError:
                    pass
                continue
            r = self._read(n, None)
            if r:
                out.append(r)
        out.sort(key=lambda r: (r.get("day", ""), r.get("project", "")), reverse=True)
        return out


def fold(roll, requests, notes, reason_of):
    """Add a window's requests to a day's rollup. Keeps no per-request state."""
    roll["runs"] = roll.get("runs", 0) + 1
    for key in ("writer_stalls", "plan_stalls"):
        if key not in notes:
            continue
        stalls = roll.setdefault(key, {"samples": 0})
        for k, v in notes[key].items():
            if k == "samples":
                stalls[k] += v
            else:
                stalls[k] = max(stalls.get(k, 0), v)
    for r in requests:
        roll["requests"] += 1
        kind = r.get("kind", "?")
        k = roll["kinds"].setdefault(kind, {"count": 0, "hist": {}, "max_ms": 0})
        k["count"] += 1
        ms = r.get("ms")
        if ms is not None:
            add_sample(k["hist"], ms)
            k["max_ms"] = max(k["max_ms"], ms)
        if r.get("outcome") == "refused":
            if r.get("http_404"):
                roll["http_404"] += 1
            else:
                why = reason_of(r, notes)
                roll["refusals"][why] = roll["refusals"].get(why, 0) + 1
        if kind in ("agent:land", "agent:resolve"):
            # Older daemons reported only the reply. An idempotent retry
            # can be answered without publishing another change.
            if r.get("outcome") == "refused":
                roll["landings"]["refused"] += 1
            elif r.get("durable") in ("1", 1) or (
                    "durable" not in r and r.get("outcome") == "answered"):
                roll["landings"]["committed"] += 1
        c = r.get("concurrent")
        if c is not None:
            add_sample(roll["queue"]["hist"], c)
            roll["queue"]["max"] = max(roll["queue"]["max"], c)
        if r.get("ws"):
            roll["agents"][r["ws"]] = roll["agents"].get(r["ws"], 0) + 1
    for c in notes.get("caps", ()):
        key = "%s (%s)" % (c["reason"], c["kind"])
        roll["cap_reasons"][key] = roll["cap_reasons"].get(key, 0) + 1
    return roll
