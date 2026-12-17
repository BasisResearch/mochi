#!/usr/bin/env python3
"""Exercise the deployed script with private daemon/build/comparator doubles.

The comparator implements tree-check's exit/JSON contract; these tests cover
checkout provenance and durable baseline policy, not Lean's fingerprint logic.
No network, daemon, toolchain or systemd service is used.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

D = Path(__file__).resolve().parent

FAKE = r'''#!/usr/bin/env python3
import json, os, pathlib, sys
p = pathlib.Path(os.environ['CASE'])
a = sys.argv[1:]
s = json.loads((p / 'state.json').read_text())
cmd = pathlib.Path(sys.argv[0]).name
if cmd == 'mochid':
    print('mochi 7890 ' + str(p / 'store') + ' /unused /unused main'); sys.exit(0)
if cmd == 'mochi':
    if a[:1] == ['log']:
        if s.get('log_exit'): sys.exit(s['log_exit'])
        if '--json' in a: print(json.dumps({'changes': s['changes']}))
        else: print(str(s['head']) + ' latest')
    elif a[:2] == ['workspace', 'new']:
        n = a[2]; b = a[a.index('--base') + 1]
        if b == 'head' and '--remote' in a:
            sys.exit('a merged view must be planned on a private store, off production')
        at = s['head'] if b == 'head' else int(b)
        # A numbered newest landing can omit an earlier concurrent main head.
        data = s['view'] if b == 'head' else s['numbered'].get(str(at), s['view'])
        root = pathlib.Path('ws') / n
        (root / '.mochi').mkdir(parents=True)
        base = {'view': s.get('marker', s['heads'])} if b == 'head' else s.get('numbered_marker', at)
        (root / '.mochi/base').write_text('view' + ''.join(' ' + str(i) for i in base['view']) if isinstance(base, dict) else str(base))
        (root / 'spec/Mochi').mkdir(parents=True)
        (root / 'spec/Mochi.lean').write_text('-- test')
        (root / 'spec/lean-toolchain').write_text('test:lean')
        (root / 'spec/model.json').write_text(json.dumps(data))
        os.utime(root / 'spec/model.json', (10, 10))
        (root / 'spec/pinned').write_text('\n'.join('approve ' + x for x in s.get('approve', [])))
        print(json.dumps(dict(ok=True, base=base, conflicted=s.get('conflicted', []))))
    sys.exit(0)
if cmd == 'lake':
    if s.get('move_on_build'):
        (p / 'state.json').write_text(json.dumps(s['move_on_build']))
    sys.exit(s.get('build_exit', 0))
if a[0] == 'tree-nodes':
    src = pathlib.Path(a[1]); out = pathlib.Path(a[3])
    out.write_text((src / 'model.json').read_text())
    pathlib.Path(str(out) + '.decls').write_text('written declarations')
    sys.exit(0)
if a[0] == 'tree-check':
    if pathlib.Path(os.environ['PATH'].split(':')[0]) != p / 'lean/test---lean/bin':
        sys.exit('tree-check did not inherit the checked toolchain')
    if s.get('compare_exit'): sys.exit(s['compare_exit'])
    old, new = [json.loads(pathlib.Path(x).read_text()) for x in a[1:3]]
    approved = [x.split()[1] for x in pathlib.Path(a[3]).read_text().splitlines()]
    changed = [k for k, v in old.items() if new.get(k) != v]
    bad = [k for k in changed if k not in approved]
    print(json.dumps(dict(ok=not bad, statements_changed=bad, spec_defs_changed=[],
         approved_changed=[k for k in changed if k in approved],
         theorems_added=[k for k in new if k not in old], meaning_changed=[])))
    sys.exit(3 if bad else 0)
raise SystemExit('unknown fake invocation: ' + str(a))
'''


class StatementCheck(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='statement-check-test-')
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name).resolve()
        self.bin = self.root / 'bin'
        self.bin.mkdir()
        for n in ('mochi', 'mochid', 'leanfacts'):
            (self.bin / n).write_text(FAKE)
            (self.bin / n).chmod(0o755)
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
        self.env = dict(os.environ, CASE=str(self.root), MOCHI_BIN_DIR=str(self.bin),
                        MOCHI_STATEMENTS_DIR=str(self.work), MOCHI_WWW=str(self.root / 'www'),
                        MOCHI_LEAN=str(self.root / 'lean'), MOCHI_TOKEN_FILE=str(self.root / 'no-token'),
                        MOCHI_TOKENS_DIR=str(self.root / 'no-tokens'))

    def state(self, at, model, **extra):
        s = dict(head=at, changes=[dict(id=at, deps=[], landed=True)], heads=[at],
                 view=model, numbered={})
        s.update(extra)
        (self.root / 'state.json').write_text(json.dumps(s))
        return s

    def run_check(self, ok=True):
        p = subprocess.run(['sh', str(D / 'mochi-statement-check')], env=self.env,
                           capture_output=True, text=True, timeout=30)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stderr + p.stdout)
        rows = json.loads(self.public.read_text())
        return rows[-1]

    def green(self):
        return json.loads((self.work / 'green.json').read_text())

    def test_actual_main_includes_concurrent_landing(self):
        original = {'old': 'unchanged', **{'RefreshStructure.' + str(i): 'type' for i in range(21)}}
        self.state(1781, original)
        self.run_check()
        # 1783's individual snapshot is from before1781; main includes both.
        self.state(1783, original, heads=[1781, 1783], changes=[
            dict(id=1781, deps=[], landed=True), dict(id=1783, deps=[], landed=True)],
            numbered={'1783': {'old': 'unchanged'}})
        v = self.run_check()
        self.assertTrue(v['ok'])
        self.assertEqual((v['at'], v['from'], v['heads']), (1783, 1781, [1781, 1783]))
        self.assertEqual(v['statements_changed'], [])

    def test_red_stays_red_then_restoration_passes(self):
        self.state(1781, {'RefreshFlat': 'original'})
        self.run_check()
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

    def test_pinned_approval_is_a_real_green(self):
        self.state(1, {'T': 'a'}); self.run_check()
        self.state(2, {'T': 'b'}, approve=['T'])
        v = self.run_check()
        self.assertEqual(v['approved_changed'], ['T'])
        self.assertEqual(self.green()['at'], 2)

    def test_head_moves_while_building(self):
        self.state(1781, {'T': 'original'}); self.run_check()
        newer = self.state(1785, {'T': 'original'})
        self.state(1784, {'T': 'bad'}, move_on_build=newer)
        v = self.run_check()
        rows = json.loads(self.public.read_text())
        stale = [r for r in rows if r.get('stale')]
        self.assertEqual((stale[-1]['at'], stale[-1]['checked_at']), (1785, 1784))
        self.assertFalse(stale[-1]['ok'])
        self.assertEqual((v['at'], v['from']), (1785, 1781))

    def test_build_and_compare_failure_do_not_advance(self):
        self.state(1, {'T': 'a'}); self.run_check()
        before = self.green()
        for extra in ({'build_exit': 1}, {'compare_exit': 4}, {'compare_exit': 75}):
            self.state(2, {'T': 'b'}, **extra)
            v = self.run_check(False)
            self.assertFalse(v['ok'])
            self.assertEqual((v['at'], v['from']), (2, 1))
            self.assertEqual(self.green(), before)

    def test_wrong_view_or_conflicted_checkout_fails_closed(self):
        self.state(1, {'T': 'a'}); self.run_check()
        before = self.green()
        for extra in ({'numbered_marker': 1}, {'conflicted': ['spec/Mochi.lean']}):
            self.state(2, {'T': 'a'}, **extra)
            v = self.run_check(False)
            self.assertEqual(v['at'], 2)
            self.assertEqual(self.green(), before)

    def test_legacy_red_and_false_self_green_are_not_baselines(self):
        self.public.parent.mkdir(parents=True)
        self.public.write_text(json.dumps([
            dict(at=1781, **{'from': 1780}, ok=True, exit=0),
            dict(at=1784, **{'from': 1781}, ok=False, exit=3),
            dict(at=1784, **{'from': 1784}, ok=True, exit=0)]))
        (self.work / 'last.at').write_text('1784')
        (self.work / 'last.nodes').write_text('tainted')
        self.state(1785, {'T': 'bad'}, numbered={'1781': {'T': 'original'}},
                   changes=[dict(id=1781, deps=[], landed=True),
                            dict(id=1785, deps=[1781], landed=True)])
        v = self.run_check(False)
        self.assertEqual((v['at'], v['from']), (1785, 1781))
        self.assertEqual(self.green()['at'], 1781)
        self.assertEqual((self.work / 'last.nodes').read_text(), 'tainted')

    def test_interrupted_bootstrap_can_retry_without_forging_a_green(self):
        self.state(1, {'T': 'a'}, build_exit=1)
        self.run_check(False)
        self.assertFalse((self.work / 'green.json').exists())
        self.state(1, {'T': 'a'})
        self.assertTrue(self.run_check()['ok'])

    def test_unknown_head_is_explicitly_non_green(self):
        self.state(1, {'T': 'a'}); self.run_check()
        before = self.green()
        self.state(2, {'T': 'a'}, log_exit=1)
        v = self.run_check(False)
        self.assertIsNone(v['at'])
        self.assertEqual(v['from'], 1)
        self.assertTrue(v['head_unknown'])
        self.assertFalse(v['ok'])
        self.assertEqual(self.green(), before)

    def test_legacy_toolchain_rebaseline_and_descendant_green_are_ignored(self):
        self.public.parent.mkdir(parents=True)
        self.public.write_text(json.dumps([
            dict(at=1, **{'from': 0}, ok=True, exit=0),
            dict(at=2, **{'from': 1}, ok=True, exit=4, rebaselined='different environment'),
            dict(at=3, **{'from': 2}, ok=True, exit=0)]))
        self.state(4, {'T': 'bad'}, numbered={'1': {'T': 'original'}},
                   changes=[dict(id=1, deps=[], landed=True),
                            dict(id=4, deps=[1], landed=True)])
        self.assertEqual(self.run_check(False)['from'], 1)

    def test_legacy_partial_main_is_not_silently_recovered(self):
        self.public.parent.mkdir(parents=True)
        self.public.write_text(json.dumps([dict(at=1783, **{'from': 1781}, ok=True, exit=0)]))
        self.state(1785, {'T': 'a'}, changes=[
            dict(id=1781, deps=[], landed=True), dict(id=1783, deps=[], landed=True),
            dict(id=1785, deps=[1781, 1783], landed=True)])
        v = self.run_check(False)
        self.assertIn('not a whole-main', v['error'])
        self.assertFalse((self.work / 'green.json').exists())

    def test_truncated_box_history_uses_explicit_clean_incident_anchor(self):
        self.public.parent.mkdir(parents=True)
        rows = [dict(at=1220, **{'from': 1220}, ok=True, exit=0)] * 296
        rows += [dict(at=1781, **{'from': 1780}, ok=True, exit=0),
                 dict(at=1783, **{'from': 1781}, ok=False, exit=3),
                 dict(at=1784, **{'from': 1783}, ok=False, exit=3),
                 dict(at=1784, **{'from': 1784}, ok=True, exit=0)]
        self.public.write_text(json.dumps(rows))
        self.state(1785, {'T': 'bad'}, numbered={'1781': {'T': 'original'}},
                   changes=[dict(id=1781, deps=[], landed=True),
                            dict(id=1785, deps=[1781], landed=True)])
        self.assertEqual(self.run_check(False)['from'], 1781)
        self.assertEqual(self.green()['at'], 1781)

    def test_unknown_or_corrupt_baseline_cannot_turn_green(self):
        self.state(1, {'T': 'a'})
        (self.work / 'last.at').write_text('0')
        self.assertIn('no verdict history', self.run_check(False)['error'])
        (self.work / 'last.at').unlink()
        # A history with no connected green is not a bootstrap opportunity.
        self.public.write_text(json.dumps([dict(at=1, **{'from': 0}, ok=False, exit=3)]))
        self.assertIn('no recoverable', self.run_check(False)['error'])
        self.public.unlink()
        self.run_check()
        g = self.green()
        (self.work / g['nodes']).write_text('corrupted')
        self.assertIn('do not agree', self.run_check(False)['error'])
        self.assertEqual(self.green(), g)


if __name__ == '__main__':
    unittest.main(verbosity=2)
