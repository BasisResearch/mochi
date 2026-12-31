#!/usr/bin/env python3
"""Numbered deployment selection, on private CLI doubles."""
import hashlib,json,os
from pathlib import Path
import subprocess,sys,tempfile,unittest
SCRIPT=Path(sys.argv[1]).resolve()
MOCHI=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None
sys.argv=sys.argv[:1]


def green():
    return dict(schema=2, at=2, heads=[2], checked_at=2, exit=0, ok=True, meaning_exact=True,
                context=hashlib.sha256(b'[1, 2]').hexdigest(), statements_changed=[],
                approved_changed=[], spec_defs_changed=[], meaning_changed=[], **{'from': 1})


class Selection(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='deploy-numbered-test-')
        self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name)
        self.client=self.root/'mochi'
        self.client.write_text('#!'+sys.executable+'\n'+r'''import json,os,sys
from pathlib import Path
root=Path(os.environ['CASE'])
a=sys.argv[1:]
with (root/'calls').open('a') as f:f.write(json.dumps(a)+'\n')
s=json.loads((root/'state').read_text())
if a[0]=='log': print(json.dumps({'changes':s['changes']}))
elif a[:2]==['workspace','new']:
 assert '--view' not in a and a[a.index('--base')+1]!='head', 'merge attempted'
 n=int(a[a.index('--base')+1]); w=Path('ws')/a[2];(w/'.mochi').mkdir(parents=True)
 (w/'.mochi/base').write_text(s.get('marker',str(n)))
 print(json.dumps(dict(ok=True,base=s.get('reply_base',n),conflicted=s.get('conflicted',[]))))
else:raise SystemExit('unexpected command')
''')
        self.client.chmod(0o755)
        self.state=dict(changes=[dict(id=1,deps=[],landed=True),dict(id=2,deps=[1],landed=True)])
        (self.root/'checked_history.py').write_bytes((SCRIPT.parents[2]/'checked_history.py').read_bytes())
        self.env=dict(os.environ,CASE=str(self.root),MOCHI_REMOTE='https://must-not-use.invalid',
                      PATH=str(self.root)+os.pathsep+os.environ['PATH'])

    def run_case(self,verdicts,success=True,revision=None):
        (self.root/'state').write_text(json.dumps(self.state))
        path=self.root/'verdicts';path.write_text(json.dumps(verdicts))
        # These cases are about WHICH REVISION IS SELECTED from the statement verdicts.
        # The deploy also requires a passing regression-suite verdict (C31-R-suite-per-head),
        # which is a separate gate with its own cases in suite_gate_test.py and
        # deploy_numbered_test.py; here every revision has one so it never interferes.
        suite=self.root/'suite'
        suite.write_text(json.dumps([dict(schema=1,at=n,ok=True,exit=0,failed=[]) for n in range(1,64)]))
        extra=[] if revision is None else ['--revision',str(revision)]
        p=subprocess.run([sys.executable,str(SCRIPT),str(self.client),'deploy','--statements',str(path),
                          '--suite',str(suite),*extra],cwd=self.root,env=self.env,capture_output=True,text=True)
        self.assertEqual(p.returncode==0,success,(p.stdout,p.stderr))
        calls=[json.loads(s) for s in (self.root/'calls').read_text().splitlines()]
        self.assertTrue(all(c[0] in ('log','workspace') for c in calls))
        return p,calls

    def test_current_root(self):
        result, calls = self.run_case([green()], revision=2)
        self.assertEqual(result.stdout.strip(), '2')
        self.assertEqual(len(calls), 2)

    def test_fork_refuses_even_with_green(self):
        self.state['changes'].append(dict(id=3, deps=[1], landed=True))
        for n in (None, 2, 3):
            result, calls = self.run_case([green()], False, n)
            self.assertIn('one checked root', result.stderr)
            self.assertTrue(all(c[0] == 'log' for c in calls))

    def test_wrong_pin_or_nonancestor(self):
        self.run_case([green()], False, 1)
        for n in (None, 2, 99):
            self.run_case([dict(green(), **{'from': n})], False)

    def test_no_implicit_green(self):
        self.run_case([], False)
        for changes in (dict(schema=1), dict(heads=[1, 2]), dict(ok=False), dict(stale=True),
                        dict(checking=True), dict(context='a'*64), dict(meaning_exact=False),
                        dict(checked_at=1), dict(exit=4), dict(approved_changed=['X'])):
            self.run_case([green(), dict(green(), **changes)], False)

    def test_bad_checkout(self):
        for change in (dict(marker='view 2'), dict(reply_base=1), dict(conflicted=['x'])):
            self.state.update(change)
            result, _ = self.run_case([green()], False)
            self.assertIn('provenance', result.stderr)
            self.state.pop(next(iter(change)))
            (self.root/'ws/deploy/.mochi/base').unlink()
            (self.root/'ws/deploy/.mochi').rmdir()
            (self.root/'ws/deploy').rmdir()


if __name__ == '__main__':
    unittest.main()
