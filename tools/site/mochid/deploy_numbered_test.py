#!/usr/bin/env python3
"""Run the Linux deploy entry point against private paths and command doubles.

No network, service or real /srv or /root is used. Exercise numbered selection,
the installed-helper contract, build failure and the final binary's identity.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


D = Path(__file__).resolve().parent


def executable(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o755)


STUB = r'''import json,os,pathlib,sys
r=pathlib.Path(os.environ['DEPLOY_CASE_ROOT']); case=os.environ['DEPLOY_CASE']
a=sys.argv[1:]; cmd=pathlib.Path(sys.argv[0]).name
if cmd=='systemctl': sys.exit(1 if a[:1]==['is-enabled'] else 0)
if cmd=='lake':
    if case=='failed': sys.exit(23)
    n=int(pathlib.Path('Mochi/BuildInfo.lean').read_text().split(':=')[1])
    for name in ['mochi','mochid','mogi']:
        p=pathlib.Path('.lake/build/bin')/name;p.parent.mkdir(parents=True,exist_ok=True)
        number=n-1 if case=='wrong-build' else n
        p.write_text('#!'+sys.executable+'\nimport sys\n'+
          ('print('+str(number)+')\n' if name=='mochi' else 'sys.exit(0)\n'))
        p.chmod(0o755)
    sys.exit(0)
if cmd!='mochi':raise SystemExit('unexpected double')
if a[0]=='clone':
    p=pathlib.Path(a[-1]);(p/'.mochi').mkdir(parents=True)
    for name in ['objects','log']:(p/'.mochi'/name).write_bytes(b'unchanged fixture')
    (r/'cloned').touch()
elif a[0]=='log':
    changes=[dict(id=1,deps=[],landed=True),dict(id=2,deps=[1],landed=True)]
    if case=='fork':
        changes.append(dict(id=3,deps=[1],landed=True))
    print(json.dumps({'changes': changes}))
elif a[:2]==['workspace','new']:
    n=a[a.index('--base')+1]
    assert n.isdecimal() and '--view' not in a, 'a deploy attempted a merge'
    (r/'selected').write_text(n)
    p=pathlib.Path('ws')/a[2];(p/'.mochi').mkdir(parents=True)
    (p/'.mochi/base').write_text(n)
    (p/'spec/Mochi/Remote').mkdir(parents=True)
    (p/'spec/Mochi/BuildInfo.lean').write_text('def buildChange : Nat := 0\n')
    (p/'spec/Mochi/Remote/Wire.lean').write_text('def version : UInt8 := 4\n')
    tools=p/'tools/site/mochid';tools.mkdir(parents=True)
    for name in ['publish-clients.sh','install-statements.sh','install-lean-versions.sh','install-build-cache.sh']:
        (tools/name).write_text('#!/bin/sh\nexit 0\n')
    # This stands for the install boundary. All preceding operations must pass
    # before either installed binaries or this marker changes.
    (tools/'install.sh').write_text('#!/bin/sh\ncp '+str(r/'srv/mochi-build/src/spec/.lake/build/bin')+'/* '+str(r/'srv/mochid/bin')+'/\ntouch '+str(r/'installed')+'\n')
    print(json.dumps(dict(ok=True,base=int(n),conflicted=[])))
else:raise SystemExit('unexpected mochi command '+str(a))
'''


def main():
    with tempfile.TemporaryDirectory(prefix='deploy-numbered-entry-') as temp:
        cases=['good', 'failed', 'wrong-build', 'old-helper', 'fork', 'red', 'pinned', 'uncertified-pin',
               'no-suite', 'failed-suite', 'forced-without-suite']
        for case in cases:
            root = Path(temp) / case
            commands = root / 'commands'
            commands.mkdir(parents=True)
            tools = root / 'scripts'
            tools.mkdir()
            # Only test-controlled literals are relocated; the entry point's
            # control flow and every actual command remain unchanged.
            text = (D / 'deploy-from-mochi.sh').read_text().replace('/srv/', str(root / 'srv') + '/')
            text = text.replace('/root', str(root / 'root'))
            (tools / 'deploy-from-mochi.sh').write_text(text)
            helper = (D / 'head-view.py').read_text() if case != 'old-helper' else 'raise SystemExit(4)\n'
            (tools / 'head-view.py').write_text(helper)
            for name in ['systemctl', 'lake']:
                executable(commands / name, '#!' + sys.executable + '\n' + STUB)
            executable(root / 'srv/mochid/bin/mochi', '#!' + sys.executable + '\n' + STUB)
            executable(root / 'srv/mochid/bin/mochid', '#!/bin/sh\nexit 0\n')
            (root / 'srv/mochi-build').mkdir()
            old = root / 'srv/mochid-src/spec/Mochi/Remote'
            old.mkdir(parents=True)
            (old / 'Wire.lean').write_text('def version : UInt8 := 4\n')
            (root / 'srv/mochid/bin/checked_history.py').write_bytes((D.parents[1] / 'checked_history.py').read_bytes())
            verdict = dict(schema=2, at=2, heads=[2], checked_at=2, exit=0, ok=case != 'red',
                           context=hashlib.sha256(b'[1, 2]').hexdigest(), meaning_exact=True,
                           statements_changed=[], approved_changed=[], spec_defs_changed=[], meaning_changed=[],
                           **{'from': 1})
            history = root / 'verdicts.json'
            history.write_text(json.dumps([verdict]))
            # The regression-suite verdict for the revision the selector will choose (2).
            suite = root / 'suite.json'
            if case == 'no-suite':
                suite.write_text(json.dumps([]))
            elif case == 'failed-suite':
                suite.write_text(json.dumps([dict(schema=1, at=2, ok=False, exit=1,
                                                  failed=['wsrm_discards_unlanded.sh'])]))
            else:
                suite.write_text(json.dumps([dict(schema=1, at=2, ok=True, exit=0, failed=[])]))
            env = dict(os.environ, PATH=str(commands) + ':' + os.environ['PATH'],
                       DEPLOY_CASE_ROOT=str(root), DEPLOY_CASE=case,
                       MOCHI_DEPLOY_STATEMENTS_FILE=str(history),
                       MOCHI_DEPLOY_SUITE_FILE=str(suite))
            env.pop('MOCHI_DEPLOY_FORCE', None)
            if case == 'forced-without-suite':
                # the operator's override, which must SAY it was forced
                suite.write_text(json.dumps([]))
                env['MOCHI_DEPLOY_FORCE'] = '1'
            env.pop('MOCHI_DEPLOY_REVISION', None)
            if case in ('pinned','uncertified-pin'):
                env['MOCHI_DEPLOY_REVISION']='2' if case=='pinned' else '3'
            proc = subprocess.run(['sh', str(tools / 'deploy-from-mochi.sh')], cwd=root,
                                  env=env, capture_output=True, text=True, timeout=30)
            good = case in ('good', 'pinned')
            assert (proc.returncode == 0) == good, (case, proc.stdout, proc.stderr)
            assert (root / 'installed').exists() == good, (case, proc.stdout, proc.stderr)
            if case == 'old-helper':
                assert not (root / 'cloned').exists()
            if good:
                assert (root / 'selected').read_text() == '2'
                assert 'deployed Mochi revision 2' in proc.stdout
            if case == 'no-suite':
                assert 'has no suite verdict' in proc.stderr, (case, proc.stderr)
            if case == 'failed-suite':
                # the refusal NAMES the gate, so nobody re-runs the suite to find out
                assert 'FAILING suite verdict' in proc.stderr and \
                       'wsrm_discards_unlanded.sh' in proc.stderr, (case, proc.stderr)
            if case == 'forced-without-suite':
                assert 'has no suite verdict' in proc.stderr, (case, proc.stderr)
            print(case + ': PASS')
        # computed, not a literal: the count said 7 while 10 cases ran, so adding a
        # case left the summary quietly wrong
        print(f'Linux deploy entry: {len(cases)} cases, mismatches 0')


if __name__ == '__main__':
    main()
