#!/usr/bin/env python3
"""Exact loaded/mapped unknown-claim replies, with unchanged resource caps.

Clone a caller-supplied store, serve each arm serially under the Cove lock,
and reject a cap refusal even when it has the expected exit code1.
"""
from pathlib import Path
import argparse,fcntl,json,os,runpy,shutil,signal,socket,subprocess,time

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--bin',type=Path,required=True)
    ap.add_argument('--fixture',type=Path,required=True)
    ap.add_argument('--workspace',type=Path)
    ap.add_argument('--flags-cache',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    r=Path(__file__).resolve().parents[2]
    if not (r/'tools/remote/full_footprint_bench.py').exists():
        r=Path.cwd().resolve()
    h=runpy.run_path(str(r/'tools/remote/full_footprint_bench.py'))
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
    binaries=args.bin.resolve();fixture=args.fixture.resolve()
    report={'binaries':{n:h['sha'](binaries/n) for n in ('mochi','mochid')},
            'fixture':str(fixture),'fixture_before':{n:h['sha'](fixture/'.mochi'/n) for n in ('objects','log')},
            'caps':'unchanged daemon defaults','modes':{},'passed':False}
    env=dict(os.environ,LEAN_NUM_THREADS='6',MOCHI_TYPED_RESOLVE='0',MOCHI_DISK_FLOOR='1G')
    for k in ('MOCHI_REMOTE','MOCHI_TOKEN','MOCHI_LEANFACTS','MOCHID_FOOTPRINT','MOCHID_FOOTPRINT_TRACE'):
        env.pop(k,None)
    def save():h['write_json'](out/'report.json',report)
    save()
    with open('/tmp/mochi-footcheck.lock','a') as lock:
        print('waiting for serial fixture lock',flush=True);fcntl.flock(lock,fcntl.LOCK_EX)
        for mode in ('loaded','footprint'):
            d=out/mode;(d/'store/.mochi').mkdir(parents=True);client=d/'client';client.mkdir()
            for n in ('objects','log'):
                subprocess.run(['cp','--reflink=auto',str(fixture/'.mochi'/n),str(d/'store/.mochi'/n)],check=True)
            if args.flags_cache:shutil.copy2(args.flags_cache.resolve(),d/'store/.mochi-flags')
            if args.workspace:shutil.copytree(args.workspace.resolve(),client/'ws/bench')
            with socket.socket() as s:s.bind(('127.0.0.1',0));port=s.getsockname()[1]
            url=f'http://127.0.0.1:{port}'
            arm={'requests':[],'passed':False};report['modes'][mode]=arm;save()
            with (d/'daemon.log').open('w') as log:
                start=time.monotonic()
                p=subprocess.Popen([str(binaries/'mochid'),'serve','--hot','--plan-pool','1',
                    '--port',str(port),'--no-mapped' if mode=='loaded' else '--footprint'],
                    cwd=d/'store',env=env,stdout=log,stderr=log,start_new_session=True)
                sampler=h['Sampler'](p,d)
                try:
                    while 'ready on' not in (d/'daemon.log').read_text():
                        if p.poll() is not None:raise RuntimeError(mode+' exited during boot')
                        if time.monotonic()-start>1200:raise TimeoutError(mode+' boot')
                        time.sleep(.2)
                    arm['boot_seconds']=round(time.monotonic()-start,3);save()
                    print(mode,'boot',arm['boot_seconds'],flush=True)
                    if not args.workspace:
                        q=subprocess.run([str(binaries/'mochi'),'workspace','new','bench','--base','head','--remote',url],
                            cwd=client,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=1800)
                        (d/'workspace.out').write_bytes(q.stdout);(d/'workspace.err').write_bytes(q.stderr)
                        if q.returncode:raise RuntimeError(mode+' workspace-new failed')
                    arm['store_before']={n:h['sha'](d/'store/.mochi'/n) for n in ('objects','log')}
                    for op in ('claim','release'):
                        sampler.reset();t=time.monotonic()
                        q=subprocess.run([str(binaries/'mochi'),op,'c27-nonexistent','--workspace','bench','--json','--remote',url],
                            cwd=client,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=1800)
                        (d/(op+'.out')).write_bytes(q.stdout);(d/(op+'.err')).write_bytes(q.stderr)
                        row={'label':op,'exit':q.returncode,'seconds':round(time.monotonic()-t,3),'memory_kB':sampler.current()}
                        cap=h['cap_refusal'](row,q.stdout,q.stderr)
                        try:payload=json.loads(q.stdout)
                        except (ValueError,UnicodeError):payload=None
                        row['cap_refusal']=cap
                        row['canonical']=q.returncode==1 and cap is None and payload=={
                            'ok':False,'error':'unknown obligation c27-nonexistent (see mochi obligations)','exit':1}
                        arm['requests'].append(row);save();print(mode,op,row['seconds'],'canonical',row['canonical'],flush=True)
                    arm['store_after']={n:h['sha'](d/'store/.mochi'/n) for n in ('objects','log')}
                    arm['passed']=arm['store_before']==arm['store_after'] and all(x['canonical'] for x in arm['requests'])
                finally:
                    arm['peak_memory_kB']=dict(sampler.whole);arm['parent_final_memory_kB']=h['proc_memory'](p.pid);save()
                    try:os.killpg(p.pid,signal.SIGTERM)
                    except ProcessLookupError:pass
                    try:p.wait(timeout=10)
                    except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
                    sampler.stop.set();sampler.thread.join(timeout=2)
        checks={}
        for op in ('claim','release'):
            for stream in ('out','err'):
                checks[op+'/'+stream]=h['equal_files'](out/'loaded'/(op+'.'+stream),out/'footprint'/(op+'.'+stream))
            for mode in ('loaded','footprint'):
                checks[mode+'/'+op+'/canonical']=next(x for x in report['modes'][mode]['requests'] if x['label']==op)['canonical']
        for mode in ('loaded','footprint'):checks[mode+'/store-unchanged']=report['modes'][mode]['passed']
        report['fixture_after']={n:h['sha'](fixture/'.mochi'/n) for n in ('objects','log')}
        checks['fixture-unchanged']=report['fixture_before']==report['fixture_after']
        report['checks']=checks;report['mismatches']=sum(not v for v in checks.values());report['passed']=all(checks.values());save()
    print('checks',len(checks),'mismatches',report['mismatches'],flush=True)
    if not report['passed']:raise SystemExit(1)

if __name__=='__main__':main()
