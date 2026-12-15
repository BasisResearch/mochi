#!/usr/bin/env python3
"""Serial loaded/mapped parity for P3's read routes on an immutable store copy."""
from pathlib import Path
import argparse,fcntl,http.client,json,os,runpy,shutil,signal,socket,subprocess,time
from urllib.parse import quote

def main():
    ap=argparse.ArgumentParser()
    for key in ('bin','fixture','out'):ap.add_argument('--'+key,type=Path,required=True)
    ap.add_argument('--flags-cache',type=Path)
    ap.add_argument('--include-p7-forge',action='store_true',help='also check the completed raw/raws/conflicts API wiring')
    ap.add_argument('--path',required=True);ap.add_argument('--cid',type=int,required=True)
    args=ap.parse_args();r=Path(__file__).resolve().parents[2]
    if not (r/'tools/remote/full_footprint_bench.py').exists():r=Path.cwd().resolve()
    h=runpy.run_path(str(r/'tools/remote/full_footprint_bench.py'))
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=False);bins=args.bin.resolve();fixture=args.fixture.resolve()
    before={n:h['sha'](fixture/'.mochi'/n) for n in ('objects','log')}
    report={'fixture':str(fixture),'fixture_before':before,'path':args.path,'cid':args.cid,'caps':'unchanged defaults',
        'binaries':{n:h['sha'](bins/n) for n in ('mochi','mochid')},'modes':{},'checks':{},'passed':False}
    env=dict(os.environ,LEAN_NUM_THREADS='6',MOCHI_TYPED_RESOLVE='0',MOCHI_DISK_FLOOR='1G')
    for k in ('MOCHI_REMOTE','MOCHI_TOKEN','MOCHI_LEANFACTS','MOCHID_FOOTPRINT','MOCHID_FOOTPRINT_TRACE'):env.pop(k,None)
    def save():h['write_json'](out/'report.json',report)
    save();inode=None
    with open('/tmp/mochi-footcheck.lock','a') as lock:
        print('waiting for serial fixture lock',flush=True);fcntl.flock(lock,fcntl.LOCK_EX)
        for mode in ('loaded','footprint'):
            d=out/mode;(d/'store/.mochi').mkdir(parents=True);(d/'client').mkdir()
            for n in ('objects','log'):subprocess.run(['cp','--reflink=auto',str(fixture/'.mochi'/n),str(d/'store/.mochi'/n)],check=True)
            if args.flags_cache:shutil.copy2(args.flags_cache.resolve(),d/'store/.mochi-flags')
            with socket.socket() as s:s.bind(('127.0.0.1',0));port=s.getsockname()[1]
            url=f'http://127.0.0.1:{port}';arm={'requests':[]};report['modes'][mode]=arm
            with (d/'daemon.log').open('w') as log:
                start=time.monotonic();p=subprocess.Popen([str(bins/'mochid'),'serve','--hot','--plan-pool','1','--port',str(port),
                    '--no-mapped' if mode=='loaded' else '--footprint'],cwd=d/'store',env=env,stdout=log,stderr=log,start_new_session=True)
                sampler=h['Sampler'](p,d)
                def request(label,target=None,command=None):
                    nonlocal inode
                    sampler.reset();t=time.monotonic();err=b''
                    if command:
                        q=subprocess.run([str(bins/'mochi'),*command,'--remote',url],cwd=d/'client',env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=1800);data,err,code=q.stdout,q.stderr,q.returncode
                    else:
                        c=http.client.HTTPConnection('127.0.0.1',port,timeout=1800)
                        try:c.request('GET',target);q=c.getresponse();code=q.status;data=q.read()
                        finally:c.close()
                    row={'label':label,'seconds':round(time.monotonic()-t,3),'expected':0 if command else 200,
                        'exit' if command else 'http_status':code,'memory_kB':sampler.current()}
                    row['cap_refusal']=h['cap_refusal'](row,data,err);row['passed']=code==row['expected'] and row['cap_refusal'] is None
                    (d/(label+'.out')).write_bytes(data);(d/(label+'.err')).write_bytes(err);arm['requests'].append(row)
                    if label=='forge-files' and mode=='loaded' and row['passed']:
                        inode=next(f['inode'] for f in json.loads(data)['files'] if '/'.join(f['path'])==args.path)
                    if mode=='footprint':
                        old=next(x for x in report['modes']['loaded']['requests'] if x['label']==label)
                        checks={label+'/result':row['passed'] and old['passed'],
                            label+'/out':h['equal_files'](d/(label+'.out'),out/'loaded'/(label+'.out')),
                            label+'/err':h['equal_files'](d/(label+'.err'),out/'loaded'/(label+'.err'))}
                        report['checks'].update(checks)
                        if row['passed'] and old['passed'] and not all(checks.values()):
                            print('WRONG BYTES',label,flush=True);row['wrong_bytes']=True
                    save();print(mode,label,row['seconds'],'passed',row['passed'],'cap',row['cap_refusal'],flush=True)
                try:
                    while 'ready on' not in (d/'daemon.log').read_text():
                        if p.poll() is not None:raise RuntimeError(mode+' exited during boot')
                        if time.monotonic()-start>1200:raise TimeoutError(mode+' boot')
                        time.sleep(.2)
                    arm['boot_seconds']=round(time.monotonic()-start,3);save();print(mode,'boot',arm['boot_seconds'],flush=True)
                    request('search-blame',command=['search','blame',args.path]);qpath=quote(args.path,safe='/')
                    queries=[('changes','changes'),('files','files')]
                    if args.include_p7_forge:queries.append(('conflicts','conflicts'))
                    queries += [('blame','blame/'+qpath),('bundle','bundle'),('tree','tree'),('history','history/'+qpath),
                        ('change','change/1'),('search','search/C27'),('histories','histories')]
                    if args.include_p7_forge:queries += [('raw','raw/'+qpath),('raws','raws')]
                    for label,q in queries:
                        request('forge-'+label,target='/api/forge/'+q)
                    request('cli-show-change',command=['show','1'])
                    for label,target in [('headck','/api/headck'),('headck-stream','/api/headck?stream'),
                        ('histories-path','/api/forge/histories-path')]:request(label,target=target)
                    if inode is None:raise RuntimeError('loaded file identity unavailable')
                    request('file-at',target=f'/api/forge/file-at/{args.cid}/{inode}?from=0&to=5')
                    report['checks'][mode+'/store-unchanged']=all(h['sha'](d/'store/.mochi'/n)==before[n] for n in ('objects','log'))
                finally:
                    arm['peak_memory_kB']=dict(sampler.whole);arm['parent_final_memory_kB']=h['proc_memory'](p.pid);save()
                    try:os.killpg(p.pid,signal.SIGTERM)
                    except ProcessLookupError:pass
                    try:p.wait(timeout=10)
                    except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
                    sampler.stop.set();sampler.thread.join(timeout=2)
        report['checks']['fixture-unchanged']=all(h['sha'](fixture/'.mochi'/n)==before[n] for n in ('objects','log'))
        report['mismatches']=sum(not x for x in report['checks'].values());report['passed']=all(report['checks'].values());save()
    print('checks',len(report['checks']),'mismatches',report['mismatches'],flush=True)
    if not report['passed']:raise SystemExit(1)

if __name__=='__main__':main()
