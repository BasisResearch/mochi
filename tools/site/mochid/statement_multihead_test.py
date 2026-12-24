#!/usr/bin/env python3
"""A run must not re-check the same heads round and round when main has forked.

C31-R-statements-loop. The rerun loop landed in 1978 exists for a real reason: systemd
does not queue a second firing of `mochi-statements@NAME.path` while the service is
active, so landings arriving DURING a run were never checked (1976/1977 were missed
while the 1975 run worked). The loop re-reads the log at the end of a round and goes
round again if main moved.

With main at THREE heads it never stopped. On the box, one run checked 2012 at 03:41,
2015 at 03:47, 2016 at 03:50, then 2012 again at 03:55, and on. Each check is about
5 minutes and up to 3.8 GB, competing with the landings it is meant to be verifying, so
a stuck run is a direct speed cost -- the lead stopped it by hand.

What this pins:

  1. NO LOOP. With a forked main, each head is checked exactly once in a run.
  2. STILL RERUNS WHEN IT SHOULD. A head ADDED during a run is still picked up, which
     is the 1976/1977 case the loop was built for and must not be regressed away.
"""
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from statement_green_test import case, fixture, report, run          # noqa: E402


def checks_per_head(root):
    """How many verdicts each head got, from the published history."""
    public = json.loads((root / "www/statements/mochi.json").read_text())
    rows = public if isinstance(public, list) else public.get("history", [])
    per = {}
    for v in rows:
        n = v.get("checked_at")
        if n is not None and not v.get("checking"):
            per[n] = per.get(n, 0) + 1
    return per


def forked_main_is_checked_once(script, root, bindir, state):
    # MOVE_AFTER is what makes this the box's case rather than a toy: a head takes about
    # five minutes to check, so a landing lands under the round and the loop goes again.
    # The question is whether round two re-checks heads already recorded at the same
    # revision -- on the box it did, for ever.
    r = run(script, root, bindir, state, CASE_AT=1781, CASE_RC=0, BUILD_RC=0,
            HEADS="2012,2015,2016", MOVE_AFTER=3)
    per = checks_per_head(root)
    assert {2012, 2015, 2016} <= set(per), f"expected the three heads, got {per}"
    repeated = {n: k for n, k in per.items() if k > 1}
    assert not repeated, (
        f"REPRODUCED: a forked main is re-checked round and round: {per}. Each of those "
        f"is about 5 minutes and up to 3.8 GB on the box, competing with landings.")
    assert r.returncode == 0, (r.returncode, r.stderr[-400:])


def a_head_added_during_a_run_is_still_checked(script, root, bindir, state):
    # MOVE_AFTER makes the log grow a new head part-way through, which is the case the
    # rerun loop exists for. Fixing the loop must not stop it noticing this.
    r = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0,
            MOVE_AFTER=2)
    per = checks_per_head(root)
    assert 1787 in per, (
        f"a head that arrived during the run was never checked: {per} -- this is the "
        f"1976/1977 regression the rerun loop was landed for")
    assert all(k == 1 for k in per.values()), f"something was checked twice: {per}"
    assert r.returncode == 0, (r.returncode, r.stderr[-400:])


def forked_green_is_not_rechecked_across_runs(script, root, bindir, state):
    """C31-R-statements-across-runs: `done` is per-run, and the path unit fires on
    every landing, so the loop fix above stopped a run re-checking itself and left
    every FIRING re-checking the whole frontier. Production's own verdict history on
    2026-12-23 had 2012 checked nine times and 2031 five, 14,574 seconds of box time
    spent re-deriving greens it had already published, each check also taking an
    agent:workspace-new slot out of the three-slot plan pool."""
    first = run(script, root, bindir, state, CASE_AT=1781, CASE_RC=0, BUILD_RC=0,
                HEADS="2012,2015,2016")
    assert first.returncode == 0, (first.returncode, first.stderr[-400:])
    assert checks_per_head(root) == {2012: 1, 2015: 1, 2016: 1}, checks_per_head(root)
    # The same frontier, the same baseline: a second firing of the path unit.
    second = run(script, root, bindir, state, CASE_AT=1781, CASE_RC=0, BUILD_RC=0,
                 HEADS="2012,2015,2016")
    per = checks_per_head(root)
    repeated = {n: k for n, k in per.items() if k > 1}
    assert not repeated, (
        f"REPRODUCED: an already-green head is re-checked by a later run: {per}. On the "
        f"box that is 4-12 minutes and a workspace-new slot per head, per landing.")
    assert "not re-checking" in second.stdout, \
        f"the reuse was not reported, so the journal cannot show why: {second.stdout[-400:]}"
    assert second.returncode == 0, (second.returncode, second.stderr[-400:])


def a_head_that_failed_is_rechecked_across_runs(script, root, bindir, state):
    """Only a clean tree-check may be reused. A failed build is an exit 5 and says
    nothing about the statements, so the next run must do the work."""
    first = run(script, root, bindir, state, CASE_AT=1781, CASE_RC=0, BUILD_RC=1,
                HEADS="2012,2015,2016")
    assert first.returncode != 0, "a failed build should have reddened the run"
    second = run(script, root, bindir, state, CASE_AT=1781, CASE_RC=0, BUILD_RC=0,
                 HEADS="2012,2015,2016")
    per = checks_per_head(root)
    assert {2012, 2015, 2016} <= set(per), (
        f"a head whose earlier verdict was a failure was treated as settled: {per}")
    assert second.returncode == 0, (second.returncode, second.stderr[-400:])


def a_sole_head_still_advances_green_when_already_green(script, root, bindir, state):
    """Reuse is confined to a FORKED frontier for a reason: only a sole head advances
    whole-main green, and green cannot advance without the build the check does. A head
    that went green while main was forked, and is then the only head left, must be
    checked again -- otherwise green sticks and every later delta is measured from a
    baseline further and further back."""
    run(script, root, bindir, state, CASE_AT=1781, CASE_RC=0, BUILD_RC=0,
        HEADS="2012,2015,2016")
    assert json.loads((state / "green.json").read_text())["at"] == 1781, \
        "a forked frontier must not advance green"
    # The other two heads have been merged away; 2012 is now main's only head, and it
    # is already green against this very baseline.
    r = run(script, root, bindir, state, CASE_AT=1781, CASE_RC=0, BUILD_RC=0, HEADS="2012")
    assert r.returncode == 0, (r.returncode, r.stderr[-400:])
    assert json.loads((state / "green.json").read_text())["at"] == 2012, (
        "green did not advance onto the sole head: reuse was applied where it costs "
        "green its only chance to move")


def a_landing_the_trigger_raced_is_still_checked(script, root, bindir, state):
    """C31-R-statements-trigger-race: the run a landing TRIGGERS can read a frontier that
    does not yet contain it, and the path unit will not fire again for a change it has
    already seen.

    On 2026-12-23 the store log moved at 02:36:31, the unit fired at 02:36:34, and the run
    printed only "not re-checking 2064 ... green is already here" and finished -- a run
    that checks nothing makes only two log calls and is over in a second, and both got the
    daemon's older view. 2066 then had no verdict until the service was started by hand an
    hour later.

    MOVE_AFTER=3 is exactly that shape: the new head appears only on the FOURTH log call. An
    unfixed run makes three (the frontier, the per-head read, the one re-read) and stops."""
    first = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0)
    assert first.returncode == 0, (first.returncode, first.stderr[-400:])
    assert checks_per_head(root) == {1786: 1}, checks_per_head(root)
    # The second firing reuses 1786 (green is already on it) and so does NO work at all --
    # and main has meanwhile gained 1787, which the daemon only admits on the third read.
    second = run(script, root, bindir, state, CASE_AT=1786, CASE_RC=0, BUILD_RC=0,
                 MOVE_AFTER=3, MOCHI_STATEMENTS_SETTLE_TRIES='2',
                 MOCHI_STATEMENTS_SETTLE_WAIT_S='0')
    per = checks_per_head(root)
    assert 1787 in per, (
        f"REPRODUCED: the landing that triggered this run was never checked: {per}. The "
        f"path unit does not fire twice for one change, so that head keeps its verdict "
        f"only if someone starts the service by hand.")
    assert per[1787] == 1, f"the raced head was checked more than once: {per}"
    assert second.returncode == 0, (second.returncode, second.stderr[-400:])


if __name__ == "__main__":
    case("a forked main is checked once, not in a loop", forked_main_is_checked_once)
    case("a head added during a run is still checked", a_head_added_during_a_run_is_still_checked)
    case("a forked green is not re-checked by a later run", forked_green_is_not_rechecked_across_runs)
    case("a head that failed is re-checked by a later run", a_head_that_failed_is_rechecked_across_runs)
    case("a sole head still advances green when already green",
         a_sole_head_still_advances_green_when_already_green)
    case("a landing the trigger raced is still checked",
         a_landing_the_trigger_raced_is_still_checked)
    sys.exit(report("statement_multihead_test", 6))
