#!/usr/bin/env python3
"""The automatic merge must not repeat a fruitless attempt every minute (Kiran, 2026-12-21).

On the box the timer fired a minute after each run ended, and each run checked the same
forked heads against the same baseline for 8-9 minutes, got the same RED verdicts,
published nothing, and started again -- continuous load, and it held
/var/lib/mochi/checked-merge/lock against manual joins the whole time.

These are unit tests of the three decisions, with no daemon and no Lean: whether an
attempt should run at all, what the key depends on, and how far the baseline is from the
heads. `auto_checked_merge_test.py` covers the rest of the worker.

    python3 tools/site/mochid/auto_merge_backoff_test.py
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from auto_checked_merge import (BACKOFF_MINUTES, Unavailable, attempt_key, backoff_due,
                                next_state, select_baseline, settled_heads, Worker)

fails = []


def check(what, got, want):
    if got == want:
        print(f"  ok   {what}")
    else:
        print(f"  FAIL {what}: got {got!r} want {want!r}")
        fails.append(what)


# What `checked_merge.numbered_green` requires of a green numbered row, so the fixtures
# are accepted for the right reason rather than by luck.
GREEN = {"ok": True, "schema": 2, "exit": 0, "statements_changed": [],
         "spec_defs_changed": [], "approved_changed": [], "meaning_changed": [],
         "meaning_exact": True, "context": "a" * 64}


def green_at(n):
    return dict(GREEN, at=n, heads=[n], checked_at=n)


# --- the key: what an attempt's outcome actually depends on -------------------------
k = attempt_key([2012, 2016, 2017], {2012: green_at(2012)}, 2011)
check("the key ignores the order of the heads",
      attempt_key([2017, 2012, 2016], {2012: green_at(2012)}, 2011), k)
check("a different baseline is a different attempt",
      attempt_key([2012, 2016, 2017], {2012: green_at(2012)}, 2005) != k, True)
check("a new head is a different attempt",
      attempt_key([2012, 2016], {2012: green_at(2012)}, 2011) != k, True)
check("a changed verdict for a head is a different attempt",
      attempt_key([2012, 2016, 2017], {2012: dict(green_at(2012), ok=False)}, 2011) != k, True)
check("a verdict for a change that is NOT a head does not matter",
      attempt_key([2012, 2016, 2017], {2012: green_at(2012), 1999: green_at(1999)}, 2011), k)

# --- the skip: the loop this exists to stop ----------------------------------------
now = 1_000_000
check("the first attempt for a key runs", backoff_due(None, k, now), None)
s1 = next_state(None, k, "red:2012", now)
check("after one red it waits", backoff_due(s1, k, now + 60) is None, False)
check("...and says how long", "waiting another 14 min" in backoff_due(s1, k, now + 60), True)
check("...and runs once the window passes",
      backoff_due(s1, k, now + BACKOFF_MINUTES[0] * 60), None)
check("a DIFFERENT key always runs at once",
      backoff_due(s1, attempt_key([2012, 2016], {}, 2011), now + 60), None)

# the window grows, so a frontier that cannot be joined stops costing anything
s2 = next_state(s1, k, "red:2012", now + BACKOFF_MINUTES[0] * 60)
check("the second red waits longer", s2["next_attempt"] - s2["at"], BACKOFF_MINUTES[1] * 60)
s = s2
for i in range(2, len(BACKOFF_MINUTES) + 3):
    s = next_state(s, k, "red:2012", s["next_attempt"])
check("the wait is capped", s["next_attempt"] - s["at"], BACKOFF_MINUTES[-1] * 60)
check("...and the attempts keep being counted", s["attempts"] >= len(BACKOFF_MINUTES), True)

# publishing clears it: the frontier moved, whatever is next is new work
sp = next_state(s, k, "published", now)
check("publishing clears the backoff", backoff_due(sp, k, now), None)
check("...and resets the count", sp["attempts"], 0)

# an unreadable or absent record must cost an attempt, never a wrong skip
check("no record at all runs", backoff_due({}, k, now), None)
check("a record with no window runs", backoff_due({"key": k}, k, now), None)
check("a record with a junk window runs", backoff_due({"key": k, "next_attempt": "soon"}, k, now), None)

# --- the ORDERING of the two bails (the hole in 2019/2022) -------------------------
# A frontier whose head already has a red verdict takes the red-head bail, which returns.
# When the skip was checked AFTER it, that branch wrote the record every minute and never
# read it, so the loop continued on that path. These assert the record is consulted for a
# red-head frontier as it is for any other.
red_key = attempt_key([2024, 2025], {2024: dict(green_at(2024), ok=False)}, None)
check("a red-head attempt records and then waits",
      backoff_due(next_state(None, red_key, "red-head", now), red_key, now + 60) is None, False)
check("...with the red-head result named in the message",
      "red-head" in (backoff_due(next_state(None, red_key, "red-head", now), red_key, now + 60) or ""), True)
check("...and runs again once the window passes",
      backoff_due(next_state(None, red_key, "red-head", now), red_key,
                  now + BACKOFF_MINUTES[0] * 60), None)
check("...while a frontier whose verdicts changed runs at once",
      backoff_due(next_state(None, red_key, "red-head", now),
                  attempt_key([2024, 2025], {2024: green_at(2024)}, None), now + 60), None)

# --- the baseline: the box used 2005 when the last common change was 2011 ------------
# frontier [2012, 2016, 2017] over 2011, with a green verdict at 2005 and none at 2011
graph = {2005: [2004], 2011: [2005], 2012: [2011], 2013: [2011], 2015: [2011],
         2016: [2013], 2017: [2015], 2004: []}
main = set(graph)


def ancestors(n):
    seen, todo = set(), [n]
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            todo.extend(graph[i])
    return seen


heads = [2012, 2016, 2017]
check("selection alone picks the older GREEN ancestor, not the last common change",
      select_baseline(heads, main, ancestors, {2005: green_at(2005)}), 2005)
check("...and picks the last common change once it has a verdict",
      select_baseline(heads, main, ancestors, {2005: green_at(2005), 2011: green_at(2011)}), 2011)
check("a red verdict at the last common change is not selected",
      select_baseline(heads, main, ancestors,
                      {2005: green_at(2005), 2011: dict(green_at(2011), ok=False)}), 2005)
check("the last common change of that frontier is 2011",
      max(set.intersection(*(ancestors(n) for n in heads)) & main), 2011)


# --- an infrastructure failure is NOT a verdict (2026-12-24) ------------------------
#
# certify() built its row red-by-default and published it from the exception branch, so a
# daemon that REFUSED a checkout while busy made the head RED with exit 5. On 2026-12-24
# that called 2080 (141.9 s) and 2081 (0.046 s) red; both checked out clean by hand, and
# the frontier then sat on "same heads and verdicts ... red:2080,2081" and would have gone
# on calling green heads red.
import hashlib
import json
import tempfile
import types


def certify_with(checkout, tmp):
    """certify() with its CHECKOUT stubbed and nothing else faked."""
    w = object.__new__(Worker)
    w.args = types.SimpleNamespace(head_verdicts=Path(tmp) / "mochi-heads.json",
                                   leanfacts=Path("/nonexistent/leanfacts"))
    w.env = {}
    w.checkout = checkout
    return w


with tempfile.TemporaryDirectory() as tmp:
    page = Path(tmp) / "mochi-heads.json"

    def refuse(number, cwd):
        raise Unavailable("mochi workspace was refused", 1)

    w = certify_with(refuse, tmp)
    raised = None
    try:
        w.certify(2080, 2073, Path("/nonexistent/nodes"), Path(tmp), lambda n: {n})
    except Unavailable as error:
        raised = error
    check("a refused checkout raises Unavailable rather than returning a verdict",
          type(raised).__name__, "Unavailable")
    check("and the outcome code is carried so the log can name it", raised.code, 1)
    check("and NO verdict row is written, so the head stays unknown",
          page.exists() and json.loads(page.read_text()) or [], [])

    # the provenance failure takes the same route
    def wrong_provenance(number, cwd):
        raise Unavailable("numbered head checkout has the wrong provenance or conflicts")

    w = certify_with(wrong_provenance, tmp)
    raised = None
    try:
        w.certify(2081, 2073, Path("/nonexistent/nodes"), Path(tmp), lambda n: {n})
    except Unavailable as error:
        raised = error
    check("a wrong-provenance checkout is also unknown, not RED",
          type(raised).__name__, "Unavailable")
    check("and it too writes no row", page.exists() and json.loads(page.read_text()) or [], [])


# --- a head's verdict survives main moving (2026-12-24 livelock) --------------------
#
# Certifying a head takes about 7 min (2080 438 s, 2085 438 s, 2086 442 s). A run that
# finished its heads and then saw main move ended "main moved during head checks; no
# publisher sent" and threw ALL of it away, so with landings every 10-20 min a frontier of
# three heads never finished -- main sat forked on [2085, 2086, 2087+] for an hour while
# agents landed onto the fork.
CTX = "c" * 64


def page(tmp, rows):
    p = Path(tmp) / f"heads-{len(list(Path(tmp).glob('heads-*')))}.json"
    p.write_text(json.dumps(rows))
    return p


def verdict_row(at, ok=True, context=CTX, frm=2073, exit_code=0):
    return dict(schema=2, at=at, heads=[at], checked_at=at, context=context,
                **{"from": frm}, ok=ok, exit=exit_code)


with tempfile.TemporaryDirectory() as tmp:
    p = page(tmp, [verdict_row(2085)])
    check("an established green is found by (head, context, baseline)",
          settled_heads(p).get((2085, CTX, 2073)), True)
    check("a different baseline is NOT reused -- the comparison was against another tree",
          settled_heads(p).get((2085, CTX, 2077)), None)
    check("a different context is not reused either",
          settled_heads(p).get((2085, "d" * 64, 2073)), None)
    # Narrowed to successes, as the statement checker's settled_contexts is: a red verdict
    # can change when the CHECKER moves, and the checker is not part of the context.
    p = page(tmp, [verdict_row(2085, ok=False, exit_code=4)])
    check("a RED verdict is not reused, so a red head is checked again",
          settled_heads(p).get((2085, CTX, 2073)), None)
    p = page(tmp, [verdict_row(2085), verdict_row(2085, ok=False, exit_code=4)])
    check("and a later red supersedes an earlier green for the same triple",
          settled_heads(p).get((2085, CTX, 2073)), None)
    p = page(tmp, [verdict_row(2085, ok=False, exit_code=4), verdict_row(2085)])
    check("while a later green supersedes an earlier red",
          settled_heads(p).get((2085, CTX, 2073)), True)

    # the behaviour: certify() must not even attempt a checkout for an established head
    def explode(number, cwd):
        raise AssertionError(f"certify re-checked head {number} although its verdict stood")

    # the context certify() will COMPUTE for this ancestor set, not a placeholder: the
    # lookup key is built inside certify from sha256(sorted(ancestors(head)))
    real_ctx = hashlib.sha256(json.dumps(sorted({2085})).encode()).hexdigest()
    established = page(tmp, [verdict_row(2085, context=real_ctx)])
    w = object.__new__(Worker)
    w.args = types.SimpleNamespace(head_verdicts=established,
                                   leanfacts=Path("/nonexistent/leanfacts"))
    w.env = {}
    w.checkout = explode
    check("certify reuses it without checking, so main moving costs nothing",
          w.certify(2085, 2073, Path("/nonexistent"), Path(tmp), lambda n: {n}), True)

print("auto_merge_backoff_test: ok" if not fails
      else f"auto_merge_backoff_test: FAILED ({len(fails)})")
sys.exit(1 if fails else 0)
