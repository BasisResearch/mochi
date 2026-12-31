#!/usr/bin/env python3
"""Exercise the deployed script with private daemon/build/comparator doubles.

The comparator implements tree-check's exit/JSON contract; these tests cover
checkout provenance and durable baseline policy, not Lean's fingerprint logic.
No network, daemon, toolchain or systemd service is used.
"""
import hashlib
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import shutil
import tempfile
import time
import unittest

D = Path(__file__).resolve().parent

FAKE = r'''#!/usr/bin/env python3
import json, os, pathlib, subprocess, sys, time
p = pathlib.Path(os.environ['CASE'])
a = sys.argv[1:]
s = json.loads((p / 'state.json').read_text())
cmd = pathlib.Path(sys.argv[0]).name
if cmd == 'mochid':
    print('mochi 7890 ' + str(p / 'store') + ' /unused /unused main'); sys.exit(0)
if cmd == 'mochi':
    if s.get('restart') == a[0] and not (p/'restarted').exists():
        (p/'restarted').touch()
        sys.exit('Connection refused')
    if a[:1] == ['log']:
        with (p / 'logs').open('a') as f: f.write('log\n')
        if s.get('confirmation_exit') and (p/'checkouts.jsonl').exists():
            sys.exit(s['confirmation_exit'])
        if s.get('hang_log'): time.sleep(60)
        if s.get('log_exit'): sys.exit(s['log_exit'])
        if '--json' in a: print(json.dumps({'changes': s['changes']}))
        else: print(str(s['head']) + ' latest')
    elif a[:2] == ['workspace', 'new']:
        with (p / 'checkouts.jsonl').open('a') as f:
            f.write(json.dumps(a) + '\n')
        if s.get('hang_checkout'):
            child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])
            (p / 'hung-child').write_text(str(child.pid))
            time.sleep(60)
        n = a[2]; b = a[a.index('--base') + 1]
        at = int(b)
        data = s['view']
        if s.get('checkout_exit'):
            sys.exit(s['checkout_exit'])
        root = pathlib.Path('ws') / n
        (root / '.mochi').mkdir(parents=True)
        base = s.get('numbered_marker', at)
        (root / '.mochi/base').write_text(str(base))
        (root / 'spec/Mochi').mkdir(parents=True)
        # The nodes this double produces are `model.json`, so the MODEL must live in the
        # .lean tree as well: the real `tree-nodes` derives its output from the .lean
        # sources, and a double whose output depends on a file outside them cannot stand
        # in for it once a caller reasons about which files the nodes depend on
        # (C31-R-statements-unchanged-lean). Same bytes, now also where they belong.
        (root / 'spec/Mochi.lean').write_text('-- test\n-- ' + json.dumps(data))
        (root / 'spec/lean-toolchain').write_text('test:lean')
        (root / 'spec/model.json').write_text(json.dumps(data))
        os.utime(root / 'spec/model.json', (10, 10))
        (root / 'spec/pinned').write_text('\n'.join('approve ' + x for x in s.get('approve', [])))
        # `move_on_build` is this double's CLOCK for "a landing arrived during the run",
        # and it ticked only on `lake`. A run that reuses the baseline's nodes never
        # builds, so the clock never ticked and the scenario could not be reached at all
        # (C31-R-statements-unchanged-lean). The checkout happens on every path, so tick
        # here too; writing the same state twice is idempotent.
        if s.get('move_on_build'):
            (p / 'state.json').write_text(json.dumps(s['move_on_build']))
        print(json.dumps(dict(ok=True, base=base, conflicted=s.get('conflicted', []))))
    sys.exit(0)
if cmd == 'lake':
    with (p / 'builds').open('a') as f: f.write('lake\n')
    if s.get('move_on_build'):
        (p / 'state.json').write_text(json.dumps(s['move_on_build']))
    sys.exit(s.get('build_exit', 0))
if a[0] == 'tree-nodes':
    with (p / 'extractions').open('a') as f: f.write('tree-nodes\n')
    src = pathlib.Path(a[1]); out = pathlib.Path(a[3])
    out.write_text((src / 'model.json').read_text())
    pathlib.Path(str(out) + '.decls').write_text('written declarations')
    sys.exit(0)
if a[0] == 'sorries':
    if s.get('sorries_exit'): sys.exit(s['sorries_exit'])
    pathlib.Path(a[2]).write_text(json.dumps(dict(files=['Mochi.lean'], sorries=[
        dict(path='Mochi.lean', line=1, kind='theorem', name='open' + str(s['head']))])))
    sys.exit(0)
if a[0] == 'tree-check':
    if pathlib.Path(os.environ['PATH'].split(':')[0]) != p / 'lean/test---lean/bin':
        sys.exit('tree-check did not inherit the checked toolchain')
    if s.get('compare_exit'): sys.exit(s['compare_exit'])
    old, new = [json.loads(pathlib.Path(x).read_text()) for x in a[1:3]]
    approved = [x.split()[1] for x in pathlib.Path(a[3]).read_text().splitlines()]
    changed = [k for k, v in old.items() if new.get(k) != v]
    bad = [k for k in changed if k not in approved]
    print(json.dumps(dict(ok=not bad, meaning_exact=True, statements_changed=bad, spec_defs_changed=[],
         approved_changed=[k for k in changed if k in approved],
         theorems_added=[k for k in new if k not in old], meaning_changed=[])))
    sys.exit(3 if bad else 0)
raise SystemExit('unknown fake invocation: ' + str(a))
'''


class LeanEnv(unittest.TestCase):
    def lean_env(self, lean, path, pin='leanprover/lean4:v4.34.1'):
        body = (D / 'mochi-statement-check').read_text().split("<<'PY'", 1)[1]
        start = body.index('def lean_env(')
        end = body.index('\ndef nodes(', start)
        ns = {'Path': Path, 'shutil': shutil, 'env': {'PATH': path}, 'lean': str(lean),
              'w': Path('/work'), 'threads': '4', 'cache': '/cache'}
        exec(compile(body[start:end], 'lean_env', 'exec'), ns)
        build = Path(tempfile.mkdtemp(prefix='lean-env-'))
        self.addCleanup(shutil.rmtree, build, True)
        (build / 'lean-toolchain').write_text(pin + '\n')
        return ns['lean_env'](build)

    def test_installed_toolchain_wins(self):
        lean = Path(tempfile.mkdtemp(prefix='lean-root-'))
        self.addCleanup(shutil.rmtree, lean, True)
        tcbin = lean / 'leanprover--lean4---v4.34.1/bin'
        tcbin.mkdir(parents=True)
        (tcbin / "lake").touch()
        got = self.lean_env(lean, '/usr/bin:/bin')
        self.assertEqual(got['PATH'], f'{tcbin}:/usr/bin:/bin')

    def test_uninstalled_pin_refuses_even_with_a_reachable_lake(self):
        lean = Path(tempfile.mkdtemp(prefix='lean-root-'))
        self.addCleanup(shutil.rmtree, lean, True)
        fake = Path(tempfile.mkdtemp(prefix='fakebin-'))
        self.addCleanup(shutil.rmtree, fake, True)
        (fake / 'lake').write_text('#!/bin/sh\n')
        (fake / 'lake').chmod(0o755)
        with self.assertRaisesRegex(RuntimeError, 'missing pinned toolchain'):
            self.lean_env(lean, str(fake))

    def test_an_unreachable_pin_refuses(self):
        lean = Path(tempfile.mkdtemp(prefix='lean-root-'))
        self.addCleanup(shutil.rmtree, lean, True)
        empty = Path(tempfile.mkdtemp(prefix='emptybin-'))
        self.addCleanup(shutil.rmtree, empty, True)
        with self.assertRaises(RuntimeError) as e:
            self.lean_env(lean, str(empty))
        self.assertIn('missing pinned toolchain', str(e.exception))


class WorkerCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='statement-check-test-')
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name).resolve()
        self.bin = self.root / 'bin'
        self.bin.mkdir()
        for n in ('mochi', 'mochid', 'leanfacts'):
            (self.bin / n).write_text(FAKE)
            (self.bin / n).chmod(0o755)
        shutil.copyfile(D.parents[1] / 'checked_history.py', self.bin / 'checked_history.py')
        (self.bin / 'mochi-project-env').write_text((D / 'mochi-project-env').read_text())
        leanbin = self.root / 'lean/test---lean/bin'
        leanbin.mkdir(parents=True)
        # The checker pins PATH; its Python doubles must also run on NixOS.
        (leanbin / 'python3').symlink_to(sys.executable)
        (leanbin / 'lake').write_text(FAKE)
        (leanbin / 'lake').chmod(0o755)
        self.work = self.root / 'work'
        self.work.mkdir()
        (self.root / 'store/.mochi').mkdir(parents=True)
        for n in ('log', 'objects'):
            (self.root / 'store/.mochi' / n).write_text('append-only fixture')
        self.public = self.root / 'www/statements/mochi.json'
        self.env = dict(os.environ, CASE=str(self.root), MOCHI_STATEMENTS_SETTLE_TRIES="0", MOCHI_BIN_DIR=str(self.bin),
                        MOCHI_STATEMENTS_DIR=str(self.work), MOCHI_WWW=str(self.root / 'www'),
                        MOCHI_LEAN=str(self.root / 'lean'), MOCHI_TOKEN_FILE=str(self.root / 'no-token'),
                        MOCHI_TOKENS_DIR=str(self.root / 'no-tokens'))

        self.seed(1, {'T': 'a'})

    def seed(self, at, model):
        nodes = self.work / 'initial.nodes'
        decls = self.work / 'initial.nodes.decls'
        nodes.write_text(json.dumps(model))
        decls.write_text('written declarations')
        receipt = dict(schema=2, at=at, heads=[at], nodes=nodes.name,
                       context=hashlib.sha256(json.dumps([at]).encode()).hexdigest(),
                       nodes_sha256=hashlib.sha256(nodes.read_bytes()).hexdigest(),
                       decls_sha256=hashlib.sha256(decls.read_bytes()).hexdigest())
        (self.work / 'green.json').write_text(json.dumps(receipt))
        self.ids = [at]

    def state(self, at, model, **extra):
        self.ids = sorted(set(self.ids + [at]))
        rows = [dict(id=n, deps=self.ids[i-1:i] if i else [], landed=True)
                for i, n in enumerate(self.ids)]
        s = dict(head=at, changes=rows, view=model)
        s.update(extra)
        (self.root / 'state.json').write_text(json.dumps(s))
        return s

    def run_check(self, ok=True):
        p = subprocess.run(['sh', str(D / 'mochi-statement-check')], env=self.env,
                           capture_output=True, text=True, timeout=30)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stderr + p.stdout)
        if ok and not self.public.exists():
            return None
        rows = json.loads(self.public.read_text())
        return rows[-1]

    def green(self):
        return json.loads((self.work / 'green.json').read_text())

    def counts(self):
        """How much Lean work the run did: builds and nodes extractions."""
        def n(name):
            f = self.root / name
            return len(f.read_text().splitlines()) if f.exists() else 0
        return n('builds'), n('extractions')


class StatementCheck(WorkerCase):
    def test_sorry_report_names_its_change_and_never_decides_the_verdict(self):
        report = self.public.parent / 'mochi-sorry.json'
        self.state(1, {'T': 'a'}); self.run_check()
        self.state(2, {'T': 'a', 'U': 'b'}); self.run_check()
        got = json.loads(report.read_text())
        self.assertEqual((got['at'], got['files']), (2, ['spec/Mochi.lean']))
        self.assertEqual(got['sorries'], [dict(path='spec/Mochi.lean', line=1, kind='theorem', name='open2')])
        # A report that fails leaves the last good one, and the verdict is still green.
        self.state(3, {'T': 'a', 'U': 'b', 'V': 'c'}, sorries_exit=4)
        self.assertTrue(self.run_check()['ok'])
        self.assertEqual(json.loads(report.read_text()), got)

    def test_wall_clock_timeout_writes_failure_and_kills_own_command_group(self):
        self.state(1, {'T': 'a'}); self.run_check()
        before = self.green()
        self.state(2, {'T': 'a'}, hang_checkout=True)
        self.env['MOCHI_STATEMENTS_TIMEOUT_SEC'] = '1'
        started = time.monotonic()
        v = self.run_check(False)
        self.assertLess(time.monotonic() - started, 5)
        self.assertEqual((v['at'], v['heads'], v['exit']), (2, [2], 124))
        self.assertTrue(v['timeout'])
        self.assertFalse(v.get('checking', False))
        self.assertEqual(self.green(), before)
        pid = (self.root / 'hung-child').read_text()
        # A zombie is already dead; it may await reaping by the host's init.
        for _ in range(20):
            child = subprocess.run(['ps', '-o', 'stat=', '-p', pid], capture_output=True, text=True)
            if not child.stdout.strip() or 'Z' in child.stdout:
                break
            time.sleep(.05)
        self.assertTrue(not child.stdout.strip() or 'Z' in child.stdout, child.stdout)

    def test_red_stays_red_then_restoration_passes(self):
        self.seed(1781, {'RefreshFlat': 'original'})
        before = self.green()
        self.state(1784, {'RefreshFlat': 'weakened'})
        for _ in range(2):
            v = self.run_check(False)
            self.assertFalse(v['ok'])
            self.assertEqual((v['at'], v['from']), (1784, 1781))
            self.assertEqual(self.green(), before)
        self.state(1785, {'RefreshFlat': 'weakened'})
        v = self.run_check(False)
        self.assertEqual((v['at'], v['from']), (1785, 1781))
        self.state(1786, {'RefreshFlat': 'original'})
        v = self.run_check()
        self.assertEqual((v['at'], v['from']), (1786, 1781))
        self.assertEqual(self.green()['at'], 1786)

    def test_candidate_cannot_approve_its_own_change(self):
        self.state(2, {'T': 'altered'}, approve=['T'])
        self.assertEqual(self.run_check(False)['approved_changed'], ['T'])
        self.assertEqual(self.green()['at'], 1)

    def test_no_second_writer(self):
        self.state(2, {'T': 'a'})
        with (self.work / 'lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.assertIsNone(self.run_check())
            self.assertFalse((self.root / 'logs').exists())
        self.assertTrue(self.run_check()['ok'])

    def test_unchanged_lean_tree_reuses_nodes_instead_of_extracting_them(self):
        """C31-R-statements-unchanged-lean: a head whose Lean tree is byte-identical to
        green's gets green's nodes, without a build or an extraction.

        Six of the eight landings 2061-2068 changed no `.lean` at all -- board items,
        docs, the box scripts -- and each paid for a full extraction. Measured on a
        current build of the real tree: `leanfacts tree-nodes` is 59.1 s for 70,225
        constants and a 195 MB nodes file, against 0.6 s for an already-warm
        `lake build`. So the extraction IS the cost, and it was being paid to re-derive
        bytes the baseline already held."""
        self.seed(1780, {'T': 'same'})
        self.state(1781, {'T': 'same'})
        self.run_check()
        self.assertEqual(self.green()['at'], 1781)
        before = self.counts()
        # A later head with the SAME Lean tree: a docs-only or board-only landing.
        self.state(1784, {'T': 'same'})
        v = self.run_check()
        self.assertEqual(v['at'], 1784)
        self.assertTrue(v['ok'], v)
        self.assertTrue(v.get('unchanged_lean'), v)
        self.assertEqual(self.counts(), before,
                         'the run built or extracted nodes for a tree identical to green')
        self.assertEqual(self.green()['at'], 1784, 'green must still advance onto it')

    def test_reuse_rechecks_policy(self):
        self.state(2, {'T': 'a'})
        self.assertTrue(self.run_check()['ok'])
        before = self.counts()
        self.state(3, {'T': 'a'}, compare_exit=4)
        self.assertFalse(self.run_check(False)['ok'])
        self.assertEqual(self.counts(), before)
        self.assertEqual(self.green()['at'], 2)

    def test_changed_lean_tree_is_still_extracted(self):
        """The converse, so the skip cannot be vacuous: a head whose tree differs does
        the work. Without this, a bug that always skipped would pass the case above."""
        self.seed(1780, {'T': 'first'})
        self.state(1781, {'T': 'first'})
        self.run_check()
        before = self.counts()
        # A different tree is a different nodes file, which this double's comparator
        # reports as a changed statement set -- red, exit 1. What matters here is only
        # that the extraction HAPPENED.
        self.state(1784, {'T': 'second'})
        v = self.run_check(False)
        self.assertFalse(v.get('unchanged_lean'), v)
        self.assertGreater(self.counts()[1], before[1],
                           'a changed Lean tree must still be extracted')

    def test_head_moves_while_building(self):
        self.seed(1781, {'T': 'original'})
        before = self.green()
        self.state(1784, {'T': 'original'})
        newer = self.state(1785, {'T': 'bad'})
        self.ids.pop()
        self.state(1784, {'T': 'original'}, move_on_build=newer)
        v = self.run_check(False)
        rows = json.loads(self.public.read_text())
        first = [r for r in rows if r.get('at') == 1784 and not r.get('checking')][-1]
        self.assertEqual((first['at'], first['checked_at'], first['from']), (1784, 1784, 1781))
        self.assertTrue(first['stale'])
        self.assertFalse(first['ok'])
        self.assertEqual(v['at'], 1785)
        self.assertEqual(self.green(), before)

    def test_build_and_compare_failure_do_not_advance(self):
        self.state(1, {'T': 'a'}); self.run_check()
        before = self.green()
        for extra in ({'build_exit': 1}, {'compare_exit': 4}, {'compare_exit': 75}):
            self.state(2, {'T': 'b'}, **extra)
            v = self.run_check(False)
            self.assertFalse(v['ok'])
            self.assertEqual((v['at'], v['from']), (2, 1))
            self.assertEqual(self.green(), before)

    def test_timeout_before_head_is_known_does_not_retry_the_network(self):
        self.state(1, {'T': 'a'}); self.run_check()
        before = self.green()
        (self.root / 'logs').unlink()
        self.state(2, {'T': 'a'}, hang_log=True)
        self.env['MOCHI_STATEMENTS_TIMEOUT_SEC'] = '.5'
        started = time.monotonic()
        v = self.run_check(False)
        self.assertLess(time.monotonic() - started, 5)
        self.assertIsNone(v['at'])
        self.assertTrue(v['timeout'] and v['head_unknown'])
        self.assertEqual(v['exit'], 124)
        self.assertEqual((self.root / 'logs').read_text(), 'log\n')
        self.assertEqual(self.green(), before)

    def test_wrong_view_or_conflicted_checkout_fails_closed(self):
        self.state(1, {'T': 'a'}); self.run_check()
        before = self.green()
        for extra in ({'numbered_marker': 1}, {'conflicted': ['spec/Mochi.lean']}):
            self.state(2, {'T': 'a'}, **extra)
            v = self.run_check(False)
            self.assertEqual(v['at'], 2)
            self.assertEqual(self.green(), before)


if __name__ == '__main__':
    unittest.main()
