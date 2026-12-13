#!/usr/bin/env python3
"""Dirty-tree repair admission on private copies.
Generate the two-head seed with tree_dup_repaircheck small NEW_SEED.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import time
import urllib.request


def hashes(root):
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in root.rglob('*') if p.is_file() and p.name != 'lock'}


def exercise(repo, root, mode, seed):
    root.mkdir()
    store, clients = root/'store', root/'clients'
    shutil.copytree(seed, store)
    clients.mkdir()
    mochi, mochid = [str(repo/'spec/.lake/build/bin'/n) for n in ('mochi','mochid')]
    env = dict(os.environ, MOCHI_TYPED_RESOLVE='0', LEAN_NUM_THREADS='6', MOCHI_DISK_FLOOR='1G')
    for key in ('MOCHI_REMOTE','MOCHI_TOKEN','MOCHI_LEANFACTS','MOCHID_FOOTPRINT'):
        env.pop(key, None)
    with socket.socket() as s:
        s.bind(('127.0.0.1',0))
        port=s.getsockname()[1]
    url=f'http://127.0.0.1:{port}'
    cmd = ([mochid,'serve','--port',str(port),'--hot','--plan-pool','2'] +
           ([] if mode=='footprint' else ['--no-mapped']) if mode!='oneshot' else
           ['python3',str(repo/'tools/remote/inetd.py'),mochid,str(store),str(port)])
    commands=[]
    with (root/'daemon.log').open('wb') as log:
        daemon=subprocess.Popen(cmd,cwd=store,env=env,stdout=log,stderr=subprocess.STDOUT)
        try:
            for _ in range(600):
                try:
                    with urllib.request.urlopen(url+'/api',timeout=.2):
                        break
                except OSError:
                    if daemon.poll() is not None:
                        raise RuntimeError('daemon stopped; see '+str(root/'daemon.log'))
                    time.sleep(.05)
            else:
                raise TimeoutError('daemon boot')
            def run(*words, exits=(0,)):
                p=subprocess.run([mochi,*words,'--remote',url],cwd=clients,env=env,
                                 capture_output=True,text=True,timeout=120)
                commands.append(dict(args=words,exit=p.returncode,stdout=p.stdout,stderr=p.stderr))
                (root/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')
                assert p.returncode in exits, commands[-1]
                return p
            run('workspace','new','repair','--base','4')
            ws=clients/'ws/repair'
            before, workspace = hashes(store/'.mochi'), hashes(ws)
            for n in (1,2):
                p=run('resolve','F101','F102','--workspace','repair',exits=(1,))
                output=p.stdout+p.stderr
                assert 'dirty-tree repair base is behind current main' in output, output
                assert 'Refresh to head and retry' in output, output
                if n==2 and mode!='oneshot':
                    assert 'refused 2 times because main moved' in output, output
                assert before==hashes(store/'.mochi'), 'refusal changed store/WAL/events'
                assert workspace==hashes(ws), 'refusal changed workspace'
            # A real refresh supplies the current causal context, rather than copying bytes.
            run('refresh','repair')
            assert (ws/'.mochi/base').read_text().strip()=='7'
            assert (ws/'later.txt').exists()
            # The refresh itself joined main's two heads with a batch. It must
            # retain the repair-refusal count across the next movement of main.
            run('workspace','new','late','--base','1')
            (clients/'ws/late/arrival.txt').write_text('arrived\n')
            run('land','late',exits=(0,3,4))
            p=run('resolve','F101','F102','--workspace','repair',exits=(1,))
            output=p.stdout+p.stderr
            if mode!='oneshot':
                assert 'refused 3 times because main moved' in output, output
            run('refresh','repair')
            assert (ws/'arrival.txt').exists()
            (ws/'dup.txt').write_text('merged\n')
            run('resolve','F101','F102','--workspace','repair')
            assert hashes(store/'.mochi')!=before, 'fresh repair did not commit'
            files=json.loads(urllib.request.urlopen(url+'/api/forge/files',timeout=30).read())
            assert 'later.txt' in json.dumps(files), files
            p=run('conflicts','--json')
            data=json.loads(p.stdout)
            assert not any(x.get('open',False) for x in data.get('items',[])), data
            return dict(mode=mode,commands=len(commands),stale_refusals=3,
                        second_refusal_explicit=(mode!='oneshot'),head_repair=True,
                        later_child_retained=True,batched_refresh_retains_count=(mode!="oneshot"),mismatches=0)
        finally:
            daemon.terminate()
            try:
                daemon.wait(timeout=5)
            except subprocess.TimeoutExpired:
                daemon.kill()
                daemon.wait()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('seed',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    root=args.output.resolve()
    root.mkdir(exist_ok=False)
    repo=Path(__file__).resolve().parents[3]
    results=[exercise(repo,root/m,m,args.seed.resolve()) for m in ('daemon','footprint','oneshot')]
    (root/'result.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))
    print('mismatches 0')


if __name__=='__main__':
    main()
