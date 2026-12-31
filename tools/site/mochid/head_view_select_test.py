#!/usr/bin/env python3
"""Numbered deployment selection, on private CLI doubles."""
import json,os
from pathlib import Path
import subprocess,sys,tempfile,unittest
SCRIPT=Path(sys.argv[1]).resolve()
MOCHI=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None
sys.argv=sys.argv[:1]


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

    def run_case(self,success=True,revision=None):
        (self.root/'state').write_text(json.dumps(self.state))
        # These cases are about WHICH REVISION IS SELECTED. The suite's verdict is a separate
        # gate with its own cases in suite_gate_test.py and deploy_numbered_test.py; here
        # every revision has a passing one so it never interferes.
        suite=self.root/'suite'
        suite.write_text(json.dumps([dict(schema=1,at=n,ok=True,exit=0,failed=[]) for n in range(1,64)]))
        extra=[] if revision is None else ['--revision',str(revision)]
        p=subprocess.run([sys.executable,str(SCRIPT),str(self.client),'deploy',
                          '--suite',str(suite),*extra],cwd=self.root,env=self.env,capture_output=True,text=True)
        self.assertEqual(p.returncode==0,success,(p.stdout,p.stderr))
        calls=[json.loads(s) for s in (self.root/'calls').read_text().splitlines()]
        self.assertTrue(all(c[0] in ('log','workspace') for c in calls))
        return p,calls

    def test_current_root(self):
        result, calls = self.run_case(revision=2)
        self.assertEqual(result.stdout.strip(), '2')
        self.assertEqual(len(calls), 2)

    def test_fork_refuses(self):
        self.state['changes'].append(dict(id=3, deps=[1], landed=True))
        for n in (None, 2, 3):
            result, calls = self.run_case(False, n)
            self.assertIn('one checked root', result.stderr)
            self.assertTrue(all(c[0] == 'log' for c in calls))

    def test_wrong_pin(self):
        self.run_case(False, 1)

    def test_bad_checkout(self):
        for change in (dict(marker='view 2'), dict(reply_base=1), dict(conflicted=['x'])):
            self.state.update(change)
            result, _ = self.run_case(False)
            self.assertIn('provenance', result.stderr)
            self.state.pop(next(iter(change)))
            (self.root/'ws/deploy/.mochi/base').unlink()
            (self.root/'ws/deploy/.mochi').rmdir()
            (self.root/'ws/deploy').rmdir()


if __name__ == '__main__':
    unittest.main()
