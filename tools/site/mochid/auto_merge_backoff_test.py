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
from auto_checked_merge import (BACKOFF_MINUTES, attempt_key, backoff_due, next_state,
                                select_baseline)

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

print("auto_merge_backoff_test: ok" if not fails
      else f"auto_merge_backoff_test: FAILED ({len(fails)})")
sys.exit(1 if fails else 0)
