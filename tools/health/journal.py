#!/usr/bin/env python3
"""Read a mochid journal into records, saying plainly what it cannot tell.

One `request id=...` line per finished request (`Mochid.endReq`), as
    request id=10 kind=agent:workspace-new ws=p6c-health ms=5066 rss_start_mb=506
    peak_mb=655 grow_mb=148 concurrent=1 path=/api/v1 outcome=answered
with the lane's phase split (`queue_ms`, `plan_ms`, `wait_ms`, `replan_ms`,
`commit_ms`) appended after `path` when the lane recorded one, and `status=` /
`reason=` added for the refusals `checkHead` answers before a request begins.

WHAT THE JOURNAL DOES NOT SAY, which this records rather than guesses:

* A finished request can carry outcome=refused:time or refused:memory.
  Separate cap diagnostics do not identify the finished request. Count those
  lines independently and never guess at a match by kind or proximity.
* `child_peak_mb` does not exist in the journal yet (MEM's field, C27-R-childcap
  and the planEnded split landed in 1897/1919; the field itself is not in these
  lines). Where it appears this reads it; where it does not, `child_peak_mb` is
  None and the summary says the per-child peak is unknown for that day.
* `kind=http ... reason=unknown-route` is a 404 for a path the daemon does not
  serve, not a failed Mochi operation. It is counted under `http_404` and kept
  out of `refusals`, because reading those as problems overstates them a lot:
  on this box most refusals in a day are that.
"""
import re

# `k=v` pairs; the value runs to the next space. `ws=` is often empty.
PAIR = re.compile(r"([a-z_]+)=([^ ]*)")
# ANCHORED on purpose: `a read exceeded the hard time cap; exiting request id=10 ...`
# also contains "request id=", and reading it as a finished request both invents a
# request and loses the reason it carries. The finished-request line is the one where
# `request id=` follows nothing but the unit prefix.
STALL = re.compile(r"^(?:mochid:\s*)?(writer|plan)-stall ")
STALL_FIELDS = {
    "writer": ("writer_ms", "phase_ms", "queued", "oldest_ms"),
    "plan": ("elapsed_ms", "slow_plans", "slow_children"),
}
REQUEST = re.compile(r"^(?:[^:]*:\s*)?request id=")
# the cap lines, which name a kind but no id (Mochid: capRefusal / the watchdog)
CAP = re.compile(r"a request \(([^)]+)\) exceeded the (memory|time) cap")
HARD_TIME = re.compile(r"a read exceeded the hard time cap; exiting request id=(\d+)")
GREW = re.compile(r"request id=(\d+) .*grew resident memory by")
# C31-R-status-nonhead-base (c): the refusal 1881 added, so a deployed fix is visible
NO_BASIS = re.compile(r"no status basis for base=(\d+)")
# mem's planEnded split (1897): a child that died, which is NOT a cap
PLAN_ENDED = re.compile(r"ended without a usable plan")

INT_FIELDS = ("id", "ms", "rss_start_mb", "peak_mb", "grow_mb", "concurrent",
              "child_peak_mb", "queue_ms", "plan_ms", "wait_ms", "replan_ms",
              "commit_ms", "status", "plan_limit_ms", "plan_limit_mb")


def parse_request(line):
    """One finished request, or None if the line is not a request line."""
    if not REQUEST.search(line):
        return None
    rec = {}
    for k, v in PAIR.findall(line):
        rec[k] = v
    if "id" not in rec or "kind" not in rec:
        return None
    # Normalize both generations of the journal before folding. The outcome
    # suffix belongs to this request, even across journal cursor boundaries.
    outcome, _, why = rec.get("outcome", "").partition(":")
    if outcome == "refused" and why:
        rec["outcome"] = outcome
        rec["reason"] = {"time": "time cap", "memory": "memory cap"}.get(why, why)
    for k in INT_FIELDS:
        if k in rec:
            try:
                rec[k] = int(rec[k])
            except ValueError:
                rec[k] = None
    rec["ws"] = rec.get("ws") or None
    # a 404 for a route the daemon does not serve is not a failed operation
    rec["http_404"] = rec.get("kind") == "http" and rec.get("status") == 404
    return rec


def parse(lines):
    """Records and the things the journal says beside them.

    Returns (requests, notes) where notes holds the lines that carry a reason the
    request line cannot: cap refusals by kind, hard-time exits and memory-growth
    exits by request id, the status-basis refusals from C31-R-status-nonhead-base,
    dead-child lines and aggregate writer and planning stall samples."""
    requests, notes = [], {"caps": [], "hard_time_ids": [], "grew_ids": [],
                           "no_basis": [], "plan_ended": 0}
    for line in lines:
        stall = STALL.match(line)
        if stall:
            kind = stall.group(1)
            metrics = STALL_FIELDS[kind]
            fields = dict(PAIR.findall(line))
            if all(re.fullmatch(r"[0-9]{1,20}", fields.get(k, "")) for k in metrics):
                stalls = notes.setdefault(kind + "_stalls", {"samples": 0})
                stalls["samples"] += 1
                for k in metrics:
                    stalls[k] = max(stalls.get(k, 0), int(fields[k]))
            continue
        m = HARD_TIME.search(line)
        if m:
            notes["hard_time_ids"].append(int(m.group(1)))
            continue
        rec = parse_request(line)
        if rec is not None:
            requests.append(rec)
            continue
        m = CAP.search(line)
        if m:
            notes["caps"].append({"kind": m.group(1), "reason": m.group(2) + " cap"})
            continue
        m = HARD_TIME.search(line)
        if m:
            notes["hard_time_ids"].append(int(m.group(1)))
            continue
        m = GREW.search(line)
        if m:
            notes["grew_ids"].append(int(m.group(1)))
            continue
        m = NO_BASIS.search(line)
        if m:
            notes["no_basis"].append(int(m.group(1)))
            continue
        if PLAN_ENDED.search(line):
            notes["plan_ended"] += 1
    return requests, notes


def reason_of(rec, notes):
    """Why one refused request was refused, or 'unknown-reason'.

    Only the reasons the journal ties to a request id can be told: its own
    outcome suffix or `reason=` field, the hard-time exit, and the memory-growth exit. Cap lines
    name a kind but no id, so they are NOT attributed here -- see `cap_reasons`."""
    if rec.get("outcome") != "refused":
        return None
    if rec.get("http_404"):
        return "http-404"
    if rec.get("reason"):
        return rec["reason"]
    if rec.get("id") in notes.get("hard_time_ids", ()):
        return "time cap"
    if rec.get("id") in notes.get("grew_ids", ()):
        return "memory cap"
    return "unknown-reason"
