#!/usr/bin/env python3
"""Small land/resolve guard checks in both HTTP server modes on private stores."""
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


def exercise(repo, root, mode):
    root.mkdir()
    store, clients, source = [root/n for n in ('store','clients','source')]
    for d in (store, clients, source):
        d.mkdir()
    mochi, mochid = [str(repo/'spec/.lake/build/bin'/n) for n in ('mochi','mochid')]
    env = dict(os.environ, MOCHI_TYPED_RESOLVE='0', LEAN_NUM_THREADS='6')
    for key in ('MOCHI_REMOTE','MOCHI_TOKEN','MOCHI_LEANFACTS'):
        env.pop(key, None)
    def local(*words):
        subprocess.run([mochi,*words], cwd=store, env=env, check=True, capture_output=True)
    (source/'shared.txt').write_text('old\n')
    local('init')
    local('snapshot','--agent','setup',str(source))
    with socket.socket() as s:
        s.bind(('127.0.0.1',0))
        port=s.getsockname()[1]
    url=f'http://127.0.0.1:{port}'
    cmd = ([mochid,'serve','--port',str(port),'--hot'] if mode=='daemon' else
           ['python3',str(repo/'tools/remote/inetd.py'),mochid,str(store),str(port)])
    commands=[]
    with (root/'daemon.log').open('wb') as log:
        daemon=subprocess.Popen(cmd,cwd=store,env=env,stdout=log,stderr=subprocess.STDOUT)
        try:
            for _ in range(300):
                try:
                    with urllib.request.urlopen(url+'/api',timeout=.2):
                        break
                except OSError:
                    if daemon.poll() is not None:
                        raise RuntimeError('daemon stopped')
                    time.sleep(.05)
            else:
                raise TimeoutError('daemon boot')
            def run(*words, exits=(0,)):
                p=subprocess.run([mochi,*words,'--remote',url],cwd=clients,env=env,
                                 capture_output=True,text=True,timeout=60)
                commands.append(dict(args=words,exit=p.returncode,stdout=p.stdout,stderr=p.stderr))
                (root/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')
                assert p.returncode in exits, commands[-1]
                return p
            for w in ('old','other'):
                run('workspace','new',w,'--base','head')
            old,other=[clients/'ws'/w for w in ('old','other')]
            (other/'shared.txt').write_text('new\n')
            for i in range(15):
                (other/f'added-{i:02}.txt').write_text(f'new{i}\n')
            run('land','other')
            (old/'own.txt').write_text('own\n')
            (old/'.mochi/reads').write_text('shared.txt\n')
            run('land','old',exits=(3,))
            run('workspace','new','fresh','--base','head')
            fresh=clients/'ws/fresh'
            for p in fresh.iterdir():
                if p.is_file():
                    shutil.copyfile(p,old/p.name)
            before, workspace = hashes(store/'.mochi'), hashes(old)
            for words in [('resolve','L3','--workspace','old'),('land','old')]:
                p=run(*words,exits=(1,))
                output=p.stdout+p.stderr
                assert 'refused:' in output and 'refresh' in output.lower(), output
                assert all(f'added-{i:02}.txt' in output for i in range(15)), output
                assert before==hashes(store/'.mochi'), 'refusal changed store/WAL/events'
                assert workspace==hashes(old), 'refusal changed workspace'
            run('resolve','L3','--workspace','fresh')
            assert hashes(store/'.mochi')!=before, 'normal resolve did not commit'
            return dict(mode=mode,commands=len(commands),refused_land=True,
                        refused_resolve=True,normal_resolve=True,mismatches=0)
        finally:
            daemon.terminate()
            try:
                daemon.wait(timeout=5)
            except subprocess.TimeoutExpired:
                daemon.kill()
                daemon.wait()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    root=args.output.resolve()
    root.mkdir(exist_ok=False)
    repo=Path(__file__).resolve().parents[3]
    results=[exercise(repo,root/m,m) for m in ('daemon','oneshot')]
    (root/'result.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))
    print('mismatches 0')


if __name__=='__main__':
    main()
