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

        # --- what a FAILING run publishes ---------------------------------------
        # run_all.sh prints a failure as "FAIL: unexpected regression failure: NAME.sh,
        # exit N", so a bare token after the colon captured the word "unexpected": the
        # 2128 verdict named its five failing gates as ['unexpected'] five times, which
        # is precisely what `gates_of` exists to prevent. And the FIRST "fuzz
        # regressions:" line is the build banner, not the tally, so `search` published
        # the banner on every run.
        body0 = script.split("<<'PY'", 1)[1]
        if 'def gates_of(' not in body0:
            check('the runner reads run_all.sh output (gates_of is gone)', 'absent', 'present')
            return 1 if FAILED else 0
        g0 = body0.index('GATE = re.compile')
        g1 = body0.index('\ndef suite_env(', g0)
        gns = {'re': __import__('re')}
        exec(compile(body0[g0:g1], 'gates_of', 'exec'), gns)
        sample = '\n'.join([
            'fuzz regressions: building current mochi, mochid, leanfacts and the libraries (6 Lean threads)',
            'PASS: auto_lane.sh (1s)',
            'FAIL: unexpected regression failure: child_cap_probe_cost.sh, exit 1',
            'XPASS: known_bug.sh unexpectedly passed',
            'fuzz regressions: 63 passed, 2 still failing as expected, 3 failed',
        ])
        got_failed, got_tally = gns['gates_of'](sample)
        check('a failing gate is named by its SCRIPT, not by the word "unexpected"',
              got_failed, ['child_cap_probe_cost.sh', 'known_bug.sh'])
        check('the tally is the tally, not the build banner',
              got_tally, 'fuzz regressions: 63 passed, 2 still failing as expected, 3 failed')
        check('a run with nothing wrong names no gate', gns['gates_of'](
            'PASS: a.sh (1s)\nfuzz regressions: 1 passed, 0 still failing as expected, 0 failed')[0],
              [])
        check('the run keeps its own log, so a failing verdict is diagnosable',
              "write_text(p.stdout + p.stderr)" in script, True)

        # --- a run that could not be PERFORMED is not a verdict ------------------
        # 2026-12-25: revision 2155's build died with "could not execute external process
        # .../bin/cc" because $MOCHI_LEAN's shim farm was recreated by hand while the run
        # was building through it. 2155 builds by hand, but the red row was treated as
        # final, so every later firing said "a failing verdict for this exact revision is
        # already published" and head-view.py refused every deploy for want of a passing
        # one. The box could not deploy at all until a later head landed.
        BUILD_FAIL = 'regression binaries did not build; no regressions were run'
        if 'unperformed' not in gns or 'def settled(' not in body0:
            check('a run that could not be performed is told apart from a verdict '
                  '(unperformed/settled are gone)', 'absent', 'present')
            return 1 if FAILED else 0
        vanished = '\n'.join([
            'fuzz regressions: building current mochi, mochid, leanfacts and the libraries (6 Lean threads)',
            "✖ [822/1864] Building Mochi.Remote.BootArrays:c.o (23ms)",
            "could not execute external process '/home/x/mochi-host/lean/leanprover--lean4---v4.34.1/bin/cc'",
            "error: external command '/home/x/.../bin/cc' exited with code 255",
            f'FAIL: {BUILD_FAIL}',
        ])
        why = gns['unperformed'](vanished, [BUILD_FAIL])
        check('a vanished toolchain is not a verdict about the tree', bool(why), True)
        check('and the row says which binary could not be run', 'cc' in why, True)
        # The error worth making is the other way round: a REAL break must stay red.
        broke = '\n'.join([
            'fuzz regressions: building current mochi, mochid, leanfacts and the libraries (6 Lean threads)',
            'error: Mochi/Remote/BootArrays.lean:12:4: unknown identifier `fooBar`',
            f'FAIL: {BUILD_FAIL}',
        ])
        check('a real build break is still a verdict', gns['unperformed'](broke, [BUILD_FAIL]), '')
        # And once a regression has reported, the suite WAS performed, whatever else the
        # log carries -- otherwise a stray line in a gate's output could retract a verdict.
        check('a run that reached a gate is a verdict',
              gns['unperformed']('PASS: a.sh (1s)\n' + vanished, [BUILD_FAIL]), '')
        check('a failing GATE is a verdict, not an unperformed run',
              gns['unperformed'](vanished, ['child_cap_probe_cost.sh']), '')

        # `settled` must agree: an inconclusive row leaves the revision to be tried again.
        s0 = body0.index('def settled(')
        s1 = body0.index('\ndef run(', s0)
        sns = {}
        rows = []
        sns['history'] = lambda: rows
        exec(compile(body0[s0:s1], 'settled', 'exec'), sns)
        rows[:] = [dict(at=2155, ok=False, exit=1, failed=[BUILD_FAIL],
                        inconclusive=True, error='the toolchain could not be run: ...')]
        check('an unperformed run does not settle the revision',
              2155 in sns['settled'](), False)
        rows[:] = [dict(at=2155, ok=False, exit=1, failed=['child_cap_probe_cost.sh'])]
        check('a real failure still settles it, so the suite is not re-run for nothing',
              sns['settled']().get(2155), False)
        rows[:] = [dict(at=2155, ok=True, exit=0, failed=[])]
        check('and a pass settles it', sns['settled']().get(2155), True)
        # Newest row wins, as `publish` says.
        rows[:] = [dict(at=2155, ok=False, exit=1, failed=[BUILD_FAIL], inconclusive=True),
                   dict(at=2155, ok=True, exit=0, failed=[])]
        check('a later pass wins over an earlier unperformed run',
              sns['settled']().get(2155), True)
        rows[:] = [dict(at=2155, ok=False, exit=1, failed=['a.sh']),
                   dict(at=2155, ok=False, exit=5, failed=['(did not run)'], inconclusive=True)]
        check('and a later unperformed run retracts an earlier one',
              2155 in sns['settled'](), False)
        rows[:] = [dict(at=2155, ok=False, exit=124, failed=['(deadline)'])]
        check('a deadline stays final, so it cannot loop on every landing',
              sns['settled']().get(2155), False)
        # The deploy gate must go on refusing while an inconclusive row stands: not a
        # verdict is not a licence.
        inconc = Path(tmp) / 'inconclusive.json'
        inconc.write_text(json.dumps([dict(schema=1, at=2155, ok=False, exit=1,
                                           failed=[BUILD_FAIL], inconclusive=True)]))
        check('the deploy still refuses a revision whose run was unperformed',
              hv.suite_verdicts(inconc)[2155]['ok'], False)
        check('a checkout that could not run is marked inconclusive too',
              "failed=['(did not run)'],\n                     inconclusive=True" in script
              or "inconclusive=True, error=str(error)" in script, True)

        # --- the toolchain the suite builds with --------------------------------
        # `run_all.sh` builds with `lake`, and the box has no elan: the toolchains are
        # directories under /opt/mochi-lean (C29-D2). Until 2026-12-25 the runner passed
        # the inherited PATH straight through, so the build failed within seconds of every
        # run, NO revision ever had a suite verdict, and head-view.py refused every
        # deployment for want of one -- the box sat on build 2115 while main reached 2125.
        # Exercise the runner's own `suite_env`, pulled out of its heredoc, rather than
        # trusting a string match.
        body = script.split("<<'PY'", 1)[1]
        if 'def suite_env(' not in body:
            check('the runner builds with the pinned toolchain (suite_env is gone)',
                  'absent', 'present')
            return 1 if FAILED else 0
        start = body.index('def suite_env(')
        end = body.index('\ndef check(', start)
        import shutil as _shutil
        ns = {'Path': Path, 'shutil': _shutil}
        leanroot = Path(tmp) / 'mochi-lean'
        src = Path(tmp) / 'checkout'
        (src / 'spec').mkdir(parents=True, exist_ok=True)
        (src / 'spec/lean-toolchain').write_text('leanprover/lean4:v4.34.1\n')
        (leanroot / 'leanprover--lean4---v4.34.1/bin').mkdir(parents=True, exist_ok=True)
        ns.update(lean=str(leanroot), env={'PATH': '/usr/bin:/bin'}, w=Path(tmp))
        exec(compile(body[start:end], 'suite_env', 'exec'), ns)
        got = ns['suite_env'](src)
        check('the pinned toolchain is on the PATH the suite builds with',
              got['PATH'].split(':')[0],
              str(leanroot / 'leanprover--lean4---v4.34.1/bin'))
        check('and the inherited PATH is kept after it',
              got['PATH'].endswith(':/usr/bin:/bin'), True)
        check('HOME is still the work directory', got['HOME'], str(Path(tmp)))
        # The runner's own client settings must not reach the gates: three of them are
        # about automation-lane behaviour and fail if their client is an automation client.
        ns['env'] = {'PATH': '/usr/bin:/bin', 'MOCHI_AUTOMATION': '1',
                     'MOCHI_TOKEN': 'production-token', 'MOCHI_AUTO_UPGRADE': '0',
                     'KEEP': 'yes'}
        handed = ns['suite_env'](src)
        for leak in ('MOCHI_AUTOMATION', 'MOCHI_TOKEN', 'MOCHI_AUTO_UPGRADE'):
            check(f'{leak} does not reach the gates', leak in handed, False)
        check('an unrelated variable is still passed through', handed.get('KEEP'), 'yes')
        ns['env'] = {'PATH': '/usr/bin:/bin'}
        # A pin with no installed toolchain and no lake anywhere must SAY SO, not build
        # with whatever is on PATH and call the verdict the tree's.
        (src / 'spec/lean-toolchain').write_text('leanprover/lean4:v9.99.9\n')
        ns['env'] = {'PATH': str(Path(tmp) / 'empty')}
        try:
            ns['suite_env'](src)
            check('an uninstalled pin refuses rather than guessing', 'accepted', 'refused')
        except RuntimeError as e:
            check('an uninstalled pin refuses rather than guessing',
                  'no Lean toolchain' in str(e), True)
        # ... but a machine that HAS a lake (a developer with elan) still runs.
        fakebin = Path(tmp) / 'fakebin'
        fakebin.mkdir(exist_ok=True)
        (fakebin / 'lake').write_text('#!/bin/sh\n')
        (fakebin / 'lake').chmod(0o755)
        ns['env'] = {'PATH': str(fakebin)}
        check('an uninstalled pin still runs where a lake is reachable',
              ns['suite_env'](src)['PATH'], str(fakebin))
        # A revision that pins nothing (the stubbed fixture store) keeps its PATH.
        (src / 'spec/lean-toolchain').unlink()
        check('a revision with no pin keeps the inherited PATH',
              ns['suite_env'](src)['PATH'], str(fakebin))
        (src / 'spec/lean-toolchain').write_text('leanprover/lean4:v4.34.1\n')
        ns['env'] = {'PATH': '/usr/bin:/bin'}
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
