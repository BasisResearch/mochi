#!/usr/bin/env python3
"""Force complete refresh RPCs in alternating A/B pairs on private stores.

Boot, flags production and workspace construction are outside the request clock.
Only objects/log and persisted flags are copied; the seed is never opened by a
daemon. Every pair compares exact replies and resulting files, modes and links.
"""
import argparse, hashlib, json, os
from pathlib import Path
import shutil, socket, stat, subprocess, threading, time

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def invoke(args, cwd, env, timeout=1800):
    r = subprocess.run(list(map(str,args)),cwd=cwd,env=env,capture_output=True,timeout=timeout)
    if r.returncode:
        raise RuntimeError((args,r.returncode,r.stdout[-2000:],r.stderr[-2000:]))
    return r

def copy_store(src,dest):
    (dest/'.mochi').mkdir(parents=True)
    for name in ('objects','log'):
        subprocess.run(['cp','-a','--reflink=auto',str(src/'.mochi'/name),
                        str(dest/'.mochi'/name)],check=True)
    if (src/'.mochi-flags').is_file():
        subprocess.run(['cp','-a','--reflink=auto',str(src/'.mochi-flags'),
                        str(dest/'.mochi-flags')],check=True)

def mem(pid):
    try:
        if 'Z' in Path(f'/proc/{pid}/stat').read_text().rsplit(')',1)[1].split()[0]:
            return 0,0
        status = Path(f'/proc/{pid}/status').read_text().splitlines()
        def value(k):
            return next((int(l.split()[1]) for l in status if l.startswith(k)),0)
        return value('VmRSS:'),value('VmHWM:')
    except (OSError,ValueError): return 0,0

def children(pid):
    ids=set()
    for p in Path(f'/proc/{pid}/task').glob('*/children'):
        try: ids.update(map(int,p.read_text().split()))
        except OSError: pass
    return ids

def manifest(root):
    result={}
    for d,dirs,files in os.walk(root):
        dirs[:]=sorted(n for n in dirs if n!='.mochi')
        for n in sorted(dirs+files):
            p=Path(d)/n
            mode=p.lstat().st_mode
            if stat.S_ISDIR(mode): continue
            result[str(p.relative_to(root))]=[stat.S_IMODE(mode),
                'link' if p.is_symlink() else 'file',
                os.readlink(p) if p.is_symlink() else sha(p)]
    return result

def one(binary,client,seed,run,behind,env,edit,cap=None):
    store,clients=run/'store',run/'clients'
    copy_store(seed,store)
    clients.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1',0)); port=sock.getsockname()[1]
    url=f'http://127.0.0.1:{port}'
    with (run/'daemon.log').open('wb') as log:
        d=subprocess.Popen([str(binary),'serve','--port',str(port),'--plan-pool','1',
            '--land-hard-ms','1800000'] +
            (['--plan-child-mb',str(cap)] if cap is not None else []),
            cwd=store,env=env,stdout=log,stderr=subprocess.STDOUT)
        stop=threading.Event()
        peak={'parent_kib':0,'worker_kib':0}
        def sample():
            while not stop.is_set():
                peak['parent_kib']=max(peak['parent_kib'],*mem(d.pid))
                for pid in children(d.pid):
                    peak['worker_kib']=max(peak['worker_kib'],*mem(pid))
                stop.wait(.02)
        watcher=None
        try:
            deadline=time.monotonic()+1800
            while 'ready on 127.0.0.1:' not in (run/'daemon.log').read_text(errors='replace'):
                if d.poll() is not None: raise RuntimeError('daemon exited during boot')
                if time.monotonic()>deadline: raise TimeoutError('daemon boot')
                time.sleep(.2)
            base='head'
            if behind:
                lg=invoke([client,'log','-n',str(behind+1),'--remote',url],clients,env).stdout
                ids=[l.split()[0] for l in lg.decode().splitlines() if l.split() and l.split()[0].isdigit()]
                if len(ids)<=behind: raise RuntimeError('not enough changes')
                base=ids[behind]
            invoke([client,'workspace','new','fx','--base',base,'--remote',url],clients,env)
            ws=clients/'ws/fx'
            if edit:
                p=ws/'README.md'
                p.write_bytes(p.read_bytes()+b'\n<!-- c27 refresh cache fixture -->\n')
                (ws/'.mochi/reads').write_text('README.md\n')
            store_before={n:sha(store/'.mochi'/n) for n in ('objects','log')}
            watcher=threading.Thread(target=sample);watcher.start()
            started=time.monotonic_ns()
            try:
                r=invoke([client,'refresh','fx','--json','--remote',url],clients,env)
            except Exception:
                stop.set();watcher.join();watcher=None
                (run/'failure.json').write_text(json.dumps({
                    'wall_s':(time.monotonic_ns()-started)/1e9,**peak},indent=2)+'\n')
                raise
            wall_ns=time.monotonic_ns()-started
            stop.set();watcher.join();watcher=None
            (run/'reply.json').write_bytes(r.stdout)
            (run/'stderr.txt').write_bytes(r.stderr)
            used_foot='foot: agent:refresh planned by planSharedLand' in (run/'daemon.log').read_text(errors='replace')
            if not used_foot:raise RuntimeError('mapped refresh did not exercise planFoot')
            reply=json.loads(r.stdout)
            marker=(ws/'.mochi/base').read_text().strip()
            if int(marker)!=reply.get('base'):raise RuntimeError('base marker differs from reply')
            if edit and not (ws/'README.md').read_bytes().endswith(b'<!-- c27 refresh cache fixture -->\n'):
                raise RuntimeError('refresh lost the nonempty edit')
            metadata={n:sha(ws/'.mochi'/n) if (ws/'.mochi'/n).is_file() else None
                      for n in ('base','tree','modes','reads')}
            (run/'metadata.json').write_text(json.dumps(metadata,sort_keys=True)+'\n')
            files=manifest(ws)
            (run/'manifest.json').write_text(json.dumps(files,sort_keys=True)+'\n')
            # The edit touches a file main left alone, so the refreshed tree must be a fresh
            # checkout of the head with that edit: contents, modes and links.
            invoke([client,'workspace','new','want','--base','head','--remote',url],clients,env)
            want=clients/'ws/want'
            if edit:
                with (want/'README.md').open('ab') as f:f.write(b'\n<!-- c27 refresh cache fixture -->\n')
            if files!=manifest(want):raise RuntimeError('refresh differs from a fresh checkout with the same edit')
            for n in ('base','modes'):
                if (ws/'.mochi'/n).read_bytes()!=(want/'.mochi'/n).read_bytes():raise RuntimeError(f'refresh left a different {n}')
            if store_before!={n:sha(store/'.mochi'/n) for n in ('objects','log')}:
                raise RuntimeError('refresh changed object/log bytes')
            row={'wall_s':wall_ns/1e9,'foot_refresh':used_foot,'base':base,'behind':behind,'edit':edit,
                 'plan_child_mib':cap,'compact_snapshots':env.get('MOCHID_REFRESH_SNAPSHOTS','default-on'),'binary_sha256':sha(binary),'reply_sha256':sha(run/'reply.json'),'stderr_sha256':sha(run/'stderr.txt'),
                 'manifest_sha256':sha(run/'manifest.json'),'metadata_sha256':sha(run/'metadata.json'),'files':len(files),**peak,'worker_observed':peak['worker_kib']>0}
            if not row['worker_observed']:row['worker_kib']=None
            (run/'result.json').write_text(json.dumps(row,indent=2)+'\n')
            print(json.dumps({'run':run.name,**row}),flush=True)
            return row
        finally:
            if d.poll() is None: d.terminate()
            try:d.wait(timeout=20)
            except subprocess.TimeoutExpired:d.kill();d.wait()
            stop.set()
            if watcher is not None:watcher.join()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--before',type=Path,required=True)
    p.add_argument('--after',type=Path,required=True)
    p.add_argument('--client',type=Path,required=True)
    p.add_argument('--seed',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--pairs',type=int,default=5)
    p.add_argument('--behind',type=int,default=5)
    p.add_argument('--edit',action='store_true')
    p.add_argument('--first',choices=['before','after'],default='before')
    p.add_argument('--compare-snapshots',action='store_true',help='same binary A/B: disable compact snapshots before, enable after')
    p.add_argument('--plan-child-mb',type=int,help='explicit private-copy diagnostic cap; omitted uses default')
    a=p.parse_args()
    if a.pairs<1 or a.behind<0 or (a.plan_child_mb is not None and a.plan_child_mb<=0):p.error('pairs must be positive and behind nonnegative')
    for n in ('before','after','client','seed','out'):setattr(a,n,getattr(a,n).resolve())
    if a.out.exists():raise RuntimeError('output directory must be new')
    a.out.mkdir(parents=True)
    env=dict(os.environ,LEAN_NUM_THREADS='6',MOCHI_LEAN_THREADS='6',MOCHI_AUTO_UPGRADE='0',
             MOCHI_DISK_FLOOR='1G')
    for k in ('MOCHI_REMOTE','MOCHI_TOKEN','MOCHID_FOOTPRINT','MOCHI_FOOTPRINT','MOCHI_MAPPED',
              'MOCHID_REFRESH_PHASES','MOCHID_PLAN_PHASES','MOCHID_REFRESH_FLAT','MOCHID_REFRESH_SNAPSHOTS','MOCHID_REFRESH_MEM'):
        env.pop(k,None)
    # Take flock outside this program, in the fleet's standard lock order.
    seed=a.out/'seed'
    copy_store(a.seed,seed)
    if not (seed/'.mochi-flags').is_file():
        invoke([a.before,'flags-table'],seed,env,3600)
    frozen={n:sha(a.seed/'.mochi'/n) for n in ('objects','log')}
    results=[]
    for i in range(1,a.pairs+1):
        pair={}
        order=['before','after']
        if (i%2==0) != (a.first=='after'):order.reverse()
        for label in order:
            trial_env=dict(env)
            if a.compare_snapshots:trial_env['MOCHID_REFRESH_SNAPSHOTS']='0' if label=='before' else '1'
            pair[label]=one(getattr(a,label),a.client,seed,a.out/f'{i}-{label}',
                            a.behind,trial_env,a.edit,a.plan_child_mb)
        for n in ('reply_sha256','stderr_sha256','manifest_sha256','metadata_sha256'):
            if pair['before'][n]!=pair['after'][n]:raise RuntimeError(f'pair {i}: {n} mismatch')
        results.append(pair)
        (a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    if frozen!={n:sha(a.seed/'.mochi'/n) for n in frozen}:raise RuntimeError('source seed changed')
    print(f'mismatches 0; {len(results)} alternating pairs',flush=True)

if __name__=='__main__':main()
