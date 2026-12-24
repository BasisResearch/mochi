#!/usr/bin/env python3
"""Numbered deployment selection, with private CLI doubles and a real forked store."""
import importlib.util,json,os
from pathlib import Path
import subprocess,sys,tempfile,unittest
SCRIPT=Path(sys.argv[1]).resolve()
MOCHI=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None
sys.argv=sys.argv[:1]


def green(at,heads=None,ok=True):
    return dict(schema=2,at=at,heads=heads or [at],ok=ok,checked_at=at,context='a'*64)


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
 assert '--no-mapped' in a and '--mapped' not in a, 'cold deploy checkout must use loaded mode'
 n=int(a[a.index('--base')+1]); w=Path('ws')/a[2];(w/'.mochi').mkdir(parents=True)
 (w/'.mochi/base').write_text(s.get('marker',str(n)))
 print(json.dumps(dict(ok=True,base=s.get('reply_base',n),conflicted=s.get('conflicted',[]))))
else:raise SystemExit('unexpected command')
''')
        self.client.chmod(0o755)
        self.state=dict(changes=[dict(id=1,deps=[],landed=True),dict(id=2,deps=[1],landed=True),dict(id=3,deps=[1],landed=True)])
        systemctl=self.root/'systemctl'
        systemctl.write_text('#!'+sys.executable+'\n'+r'''import json,os,sys
from pathlib import Path
assert sys.argv[1:]==['show','mochi-statements@mochi.service','--timestamp=unix','--property=ActiveState','--property=ExecMainStartTimestamp']
p=Path(os.environ['CASE'])/'checker'
s=json.loads(p.read_text()) if p.exists() else {'ActiveState':'active','ExecMainStartTimestamp':'@1700000000'}
for key in ('ActiveState','ExecMainStartTimestamp'):
 if key in s: print(key+'='+s[key])
sys.exit(s.get('exit',0))
''')
        systemctl.chmod(0o755)
        self.env=dict(os.environ,CASE=str(self.root),MOCHI_REMOTE='https://must-not-use.invalid',
                      PATH=str(self.root)+os.pathsep+os.environ['PATH'])

    def checking(self,at=2,heads=None):
        return dict(green(at,heads),checking=True,ok=False,checked_at=None,
                    checked='2023-11-14T22:13:21Z')

    def checker(self,state='inactive',start='@1700000000',exit=0):
        (self.root/'checker').write_text(json.dumps(dict(ActiveState=state,ExecMainStartTimestamp=start,exit=exit)))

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
        self.assertIn('--mapped', calls[0])
        self.assertNotIn('--no-mapped', calls[0])
        return p,calls

    def test_newest_green_numbered_not_largest_head_of_joined_green(self):
        p,calls=self.run_case([green(1),green(2),green(3,[2,3])])
        self.assertEqual(p.stdout,'2\n')
        self.assertEqual(calls[-1][calls[-1].index('--base')+1],'2')

    def test_names_the_landed_changes_a_deploy_leaves_out(self):
        self.state['changes'][2]['intent']='Send the token'
        p,_=self.run_case([green(2)])
        self.assertIn('NOT in this deploy: landed change 3: Send the token',p.stderr)
        self.assertNotIn('landed change 1',p.stderr)

    def test_a_join_leaves_nothing_out(self):
        self.state['changes'].append(dict(id=4,deps=[2,3],landed=True))
        p,_=self.run_case([green(4)])
        self.assertNotIn('NOT in this deploy',p.stderr)

    def test_multihead_no_green_refuses_before_checkout(self):
        p,calls=self.run_case([green(3,[2,3])],False)
        self.assertIn('no green numbered revision',p.stderr)
        self.assertEqual(len(calls),1)

    def test_legacy_false_greens_are_ignored(self):
        row=green(2);del row['schema']
        _,calls=self.run_case([row],False)
        self.assertEqual(len(calls),1)

    def test_unlanded_green_is_ignored(self):
        self.state['changes'].append(dict(id=9,deps=[3],landed=False))
        _,calls=self.run_case([green(9)],False)
        self.assertEqual(len(calls),1)

    def test_later_red_invalidates_old_green(self):
        _,calls=self.run_case([green(2),green(2,ok=False)],False)
        self.assertEqual(len(calls),1)

    def test_stopped_checker_does_not_mask_completed_green(self):
        self.checker()
        p,_=self.run_case([green(2),self.checking()])
        self.assertEqual(p.stdout,'2\n')

    def test_new_invocation_does_not_own_old_checking_row(self):
        self.checker('activating',start='@1700000100')
        p,_=self.run_case([green(2),self.checking()])
        self.assertEqual(p.stdout,'2\n')

    def test_retry_on_another_view_supersedes_old_checking_row(self):
        self.checker('activating')
        p,_=self.run_case([green(2),self.checking(),self.checking(3,[2,3])])
        self.assertEqual(p.stdout,'2\n')

    def test_current_live_check_still_blocks(self):
        self.checker('activating')
        _,calls=self.run_case([green(2),self.checking()],False)
        self.assertEqual(len(calls),1)

    def test_unknown_checker_liveness_still_blocks(self):
        self.checker(exit=1)
        _,calls=self.run_case([green(2),self.checking()],False)
        self.assertEqual(len(calls),1)

    def test_orphan_check_does_not_hide_completed_red(self):
        self.checker('failed')
        _,calls=self.run_case([green(2),green(2,ok=False),self.checking()],False)
        self.assertEqual(len(calls),1)

    def test_orphan_check_without_completed_green_is_not_a_certificate(self):
        self.checker()
        _,calls=self.run_case([self.checking()],False)
        self.assertEqual(len(calls),1)

    def test_single_head_without_verdict_is_numbered(self):
        self.state['changes'][-1]['deps']=[2]
        p,_=self.run_case([])
        self.assertEqual(p.stdout,'3\n')

    def test_first_deploy_allows_a_sole_head_with_only_legacy_green(self):
        self.state['changes'][-1]['deps']=[2]
        p,_=self.run_case([dict(at=3,ok=True,exit=0)],revision=3)
        self.assertEqual(p.stdout,'3\n')

    def test_legacy_red_refuses_even_a_sole_head_and_self_green(self):
        self.state['changes'][-1]['deps']=[2]
        _,calls=self.run_case([dict(at=3,ok=False,exit=3),dict(at=3,ok=True,exit=0)],False,revision=3)
        self.assertEqual(len(calls),1)

    def test_single_head_known_red_refuses(self):
        self.state['changes'][-1]['deps']=[2]
        _,calls=self.run_case([green(3,ok=False)],False)
        self.assertEqual(len(calls),1)

    def test_unfinished_check_is_not_a_green(self):
        row=green(2);row['checked_at']=None
        self.run_case([row],False)

    def test_checkout_provenance_conflicts_and_view_marker_refuse(self):
        for field,value in [('reply_base',3),('marker','view 2 3'),('conflicted',['F7'])]:
            with self.subTest(field=field):
                self.state[field]=value
                self.run_case([green(2)],False)
                del self.state[field]

    def test_bad_verdict_history_refuses(self):
        self.run_case({},False)

    def test_explicit_green_pin_does_not_select_newer_green(self):
        p,_=self.run_case([green(1),green(2)],revision=1)
        self.assertEqual(p.stdout,'1\n')

    def test_explicit_single_head_pin_needs_no_pending_verdict(self):
        self.state['changes'][-1]['deps']=[2]
        p,_=self.run_case([],revision=3)
        self.assertEqual(p.stdout,'3\n')

    def test_explicit_pin_refuses_unlanded_red_and_uncertified_revision(self):
        for number in [0,2,9]:
            with self.subTest(number=number):
                _,calls=self.run_case([],False,revision=number)
                self.assertTrue(all(c[0]=='log' for c in calls))
        self.run_case([green(2),green(2,ok=False)],False,revision=2)

    @unittest.skipIf(MOCHI is None,'pass native mochi for the real store test')
    def test_real_two_head_store_checks_out_green_without_append(self):
        root=self.root/'real';root.mkdir();src=self.root/'src';src.mkdir()
        (src/'a').write_text('base\n')
        env=dict(os.environ,MOCHI_AUTO_UPGRADE='0',MOCHI_NO_MIRROR='1')
        for key in ('MOCHI_REMOTE','MOCHI_EXPECT_LOG_FILE','MOCHI_JOINED_RECEIPT','MOCHI_CHECKED_HEAD'):env.pop(key,None)
        def call(*args):return subprocess.check_output([str(MOCHI),*args],cwd=root,env=env)
        call('init');call('snapshot',str(src))
        call('workspace','new','a','--base','1');call('workspace','new','b','--base','1')
        (root/'ws/a/from-a').write_text('A\n');call('land','a')
        (root/'ws/b/from-b').write_text('B\n');call('land','b')
        before=[(root/'.mochi'/name).read_bytes() for name in ('objects','log')]
        path=self.root/'green';path.write_text(json.dumps([green(2)]))
        # a passing suite verdict for the revision this selects: the subject here is that
        # a two-head store checks out the green one WITHOUT appending a merge, not the
        # suite gate (C31-R-suite-per-head, covered in suite_gate_test.py)
        suite=self.root/'real-suite';suite.write_text(json.dumps([dict(schema=1,at=2,ok=True,exit=0,failed=[])]))
        p=subprocess.run([sys.executable,str(SCRIPT),str(MOCHI),'deploy','--statements',str(path),
                          '--suite',str(suite)],cwd=root,env=env,capture_output=True,text=True)
        self.assertEqual(p.returncode,0,p.stderr)
        self.assertEqual(p.stdout,'2\n')
        self.assertTrue((root/'ws/deploy/from-a').is_file())
        self.assertFalse((root/'ws/deploy/from-b').exists())
        self.assertEqual((root/'ws/deploy/.mochi/base').read_text().strip(),'2')
        self.assertEqual(before,[(root/'.mochi'/name).read_bytes() for name in ('objects','log')])


if __name__=='__main__':unittest.main(verbosity=2)
