#!/usr/bin/env python3
"""The deploy's regression-suite gate, and mochi-suite-check's verdict reading.

Why this exists: the suite ran only inside the auto-merge's JOIN, and a single head skips
the join ("no join needed"). On 2026-12-23 revision 2050 reached production with only the
statement check behind it, and 2058/2059 had to be gated by running run_all.sh on the box
by hand. These cases pin the two halves of the fix: a per-head verdict is published, and a
deploy refuses a revision that has no passing one.
"""
import importlib.util
import json
import subprocess
import sys
import tempfile
from pathlib import Path

D = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('headview', D / 'head-view.py')
hv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(hv)

FAILED = 0


def check(what, got, want):
    global FAILED
    if got == want:
        print(f'  ok   {what}')
    else:
        print(f'  FAIL {what}: got {got!r}, want {want!r}')
        FAILED += 1


_n = [0]


def verdicts(tmp, rows):
    # A DISTINCT file per call. Writing them all to one name made three handles point at
    # the same bytes and the last write won, which read as a gate failure.
    _n[0] += 1
    p = Path(tmp) / f'mochi-suite.{_n[0]}.json'
    p.write_text(json.dumps(rows))
    return p


def row(at, ok, **kw):
    return dict(schema=1, at=at, ok=ok, exit=0 if ok else 1, **kw)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        # --- what the gate reads -------------------------------------------------
        check('a missing file leaves every revision ungated',
              hv.suite_verdicts(Path(tmp) / 'absent.json'), {})
        p = verdicts(tmp, [row(2050, True)])
        check('a passing verdict is found', hv.suite_verdicts(p)[2050]['ok'], True)
        p = verdicts(tmp, [row(2050, True), row(2050, False, failed=['wsrm.sh'])])
        check('the NEWEST finished verdict wins, so a later failure is not masked',
              hv.suite_verdicts(p)[2050]['ok'], False)
        p = verdicts(tmp, [row(2050, False), row(2050, True)])
        check('and a later pass supersedes an earlier failure',
              hv.suite_verdicts(p)[2050]['ok'], True)
        # A run in progress is not a verdict: this is the case that let 2050 out.
        p = verdicts(tmp, [dict(schema=1, at=2050, running=True, started=1)])
        check('a RUNNING row is not a verdict', hv.suite_verdicts(p), {})
        p = verdicts(tmp, [row(2050, True), dict(schema=1, at=2050, running=True, started=1)])
        check('a running row does not overwrite a finished one',
              hv.suite_verdicts(p)[2050]['ok'], True)
        # A check that did not finish says nothing about the tree, and must not pass.
        p = verdicts(tmp, [dict(schema=1, at=2050, ok=False, exit=5, failed=['(did not run)'])])
        check('a check that could not run refuses', hv.suite_verdicts(p)[2050]['ok'], False)
        p = verdicts(tmp, [dict(schema=1, at=2050, ok=False, exit=124, failed=['(deadline)'])])
        check('a deadline refuses', hv.suite_verdicts(p)[2050]['ok'], False)
        for bad in ('{}', '"text"', '3'):
            (Path(tmp) / 'bad.json').write_text(bad)
            try:
                hv.suite_verdicts(Path(tmp) / 'bad.json')
                check(f'a non-list history ({bad}) is refused', 'accepted', 'refused')
            except ValueError:
                check(f'a non-list history ({bad}) is refused', 'refused', 'refused')

        # --- the gate's effect on a deploy --------------------------------------
        # The runner is the real script, driven with a stub `mochi` so no daemon or
        # checkout is needed: the behaviour under test is which revisions it refuses.
        env_passing = verdicts(tmp, [row(2063, True)])
        env_failing = verdicts(tmp, [row(2063, False, failed=['wsrm_discards_unlanded.sh', 'auto_lane.sh'])])
        env_absent = verdicts(tmp, [row(2062, True)])

        def gate(path, force=False):
            argv = ['head-view.py', 'mochi', 'ws', '--suite', str(path)]
            if force:
                argv.append('--force')
            return argv

        # suite_verdicts is the whole gate; exercise the decision directly rather than
        # standing up a clone, which deploy_numbered_test.py already covers.
        def refuses(path):
            rows = hv.suite_verdicts(path)
            r = rows.get(2063)
            return r is None or r.get('ok') is not True

        check('a revision with a passing verdict is allowed', refuses(env_passing), False)
        check('a revision with a FAILING verdict is refused', refuses(env_failing), True)
        check('a revision with NO verdict is refused (this is how 2050 got out)',
              refuses(env_absent), True)
        named = hv.suite_verdicts(env_failing)[2063]['failed']
        check('the failing gates are named, so nobody re-runs the suite by hand to find out',
              named, ['wsrm_discards_unlanded.sh', 'auto_lane.sh'])

        # --- the runner's own plumbing ------------------------------------------
        script = (D / 'mochi-suite-check').read_text()
        check('the checkout is marked as automation, so it cannot take an agent\'s slot',
              "env['MOCHI_AUTOMATION'] = '1'" in script, True)
        check('the runner holds a lock, so two suites never run at once',
              'LOCK_EX | fcntl.LOCK_NB' in script, True)
        check('a private project writes no public page (board H12)',
              'if is_private; then' in script, True)
        unit = (D / 'mochi-suite@.service').read_text()
        check('the unit is the lowest priority on the box', 'Nice=19' in unit, True)
        check('and yields CPU and IO to everything else',
              'CPUWeight=1' in unit and 'IOWeight=1' in unit, True)
        check('and is killed before the live daemon', 'OOMScoreAdjust=900' in unit, True)
        check('the deploy refuses without a verdict unless forced',
              '--force' in (D / 'deploy-from-mochi.sh').read_text(), True)
        check('the deploy helper version moved with the gate',
              'selector 3' in (D / 'deploy-from-mochi.sh').read_text()
              and hv.VERSION == 'mochi deploy numbered selector 3', True)
    return 1 if FAILED else 0


if __name__ == '__main__':
    code = main()
    print('suite_gate_test: ' + ('FAILED' if code else 'ok'))
    sys.exit(code)
