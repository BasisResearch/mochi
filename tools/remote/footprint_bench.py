#!/usr/bin/env python3
"""Run loaded first, then default/footprint with --compare REF; fixtures unchanged.
Linux-only: reports RSS/HWM and sampled PSS. STOP in OUT terminates only this run.
The land path can still use the explicit P4 compatibility loader.
"""
import fcntl,json,os,pathlib,shutil,subprocess,time,threading
import argparse,socket,signal
parser=argparse.ArgumentParser(description='Cove daemon A/B: frozen binaries, serialized load, request timings, RSS/PSS and exact differential checks.')
parser.add_argument('--bin',required=True,type=pathlib.Path,help='directory containing mochi and mochid')
parser.add_argument('--fixture',required=True,type=pathlib.Path,help='store directory containing .mochi/objects and .mochi/log')
parser.add_argument('--out',required=True,type=pathlib.Path,help='new output directory; existing results are never overwritten')
parser.add_argument('--mode',choices=['loaded','footprint','default'],required=True)
parser.add_argument('--compare',type=pathlib.Path,help='completed reference output directory')
parser.add_argument('--port',type=int,default=0)
parser.add_argument('--boot-timeout',type=int,default=360,help='seconds to wait for "ready on" (default 360; a cold loaded boot on a large store can exceed it)')
parser.add_argument('--lock',type=pathlib.Path,default=pathlib.Path('/tmp/mochi-footcheck.lock'))
args=parser.parse_args()
if not pathlib.Path('/proc/self/status').exists():parser.error('memory measurement requires Linux /proc')
out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
bin=out/'bin';bin.mkdir()
for n in ['mochi','mochid']:shutil.copy2(args.bin.resolve()/n,bin/n)
lock=args.lock.open('a');fcntl.flock(lock,fcntl.LOCK_EX)
store=out/'store';client=out/'client';(store/'.mochi').mkdir(parents=True);client.mkdir()
source=args.fixture.resolve()/'.mochi'
for n in ['objects','log']:
 r=subprocess.run(['cp','--reflink=auto',str(source/n),str(store/'.mochi'/n)],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
 if r.returncode:shutil.copy2(source/n,store/'.mochi'/n)
port=args.port
if not port:
 with socket.socket() as reserve:
  reserve.bind(('127.0.0.1',0));port=reserve.getsockname()[1]
url=f'http://127.0.0.1:{port}'
env={**os.environ,'MOCHI_TYPED_RESOLVE':'0'}
if args.mode=='default':env.pop('MOCHID_FOOTPRINT',None)
else:env['MOCHID_FOOTPRINT']='1' if args.mode=='footprint' else '0'
serve_args=['serve','--hot','--plan-pool','1','--port',str(port)]
if args.mode=='loaded':serve_args+=['--no-mapped']
log=(out/'daemon.log').open('w');timer=time.monotonic()
p=subprocess.Popen([str(bin/'mochid'),*serve_args],cwd=store,env=env,stdout=log,stderr=log,start_new_session=True)
def mem():
 d={}
 for line in pathlib.Path(f'/proc/{p.pid}/status').read_text().splitlines():
  if line.startswith(('VmRSS:','VmHWM:')):
   k,v,*_=line.split();d[k[:-1]]=int(v)
 return d
peaks={};aggregate_peak=0;pss_peak=0;stop=threading.Event()
def sample():
 global aggregate_peak,pss_peak
 while not stop.is_set():
  ids={p.pid};scan=[p.pid]
  for pid in scan:
   try:
    for task in pathlib.Path(f'/proc/{pid}/task').iterdir():
     for raw in (task/'children').read_text().split():
      cid=int(raw)
      if cid not in ids:ids.add(cid);scan.append(cid)
   except OSError:pass
  if (out/'STOP').exists():
   try:os.killpg(p.pid,signal.SIGTERM)
   except ProcessLookupError:pass
   stop.set()
  total=0;pss_total=0
  for pid in ids:
   try:
    d={}
    for line in pathlib.Path(f'/proc/{pid}/status').read_text().splitlines():
     if line.startswith(('VmRSS:','VmHWM:','PPid:')):
      k,v,*_=line.split();d[k[:-1]]=int(v)
    for line in pathlib.Path(f'/proc/{pid}/smaps_rollup').read_text().splitlines():
     if line.startswith('Pss:'):d['Pss']=int(line.split()[1]);pss_total+=d['Pss']
    total+=d.get('VmRSS',0)
    r=peaks.setdefault(str(pid),{'PPid':d.get('PPid'),'parent':pid==p.pid})
    for k in ['VmRSS','VmHWM','Pss']:r[k]=max(r.get(k,0),d.get(k,0))
   except OSError:pass
  aggregate_peak=max(aggregate_peak,total);pss_peak=max(pss_peak,pss_total)
  out.joinpath('sampled-memory.json').write_text(json.dumps({'peaks':peaks,'aggregate_RSS_peak_kB':aggregate_peak,'aggregate_PSS_peak_kB':pss_peak},indent=2)+'\n')
  stop.wait(.2)
watcher=threading.Thread(target=sample,daemon=True);watcher.start()
report={'mode':args.mode,'binary':str(bin/'mochid'),'serve_args':serve_args,
        'MOCHID_FOOTPRINT':env.get('MOCHID_FOOTPRINT'),'requests':[]}

def cli(args):
 start=time.monotonic()
 r=subprocess.run([str(bin/'mochi'),*args,'--remote',url],cwd=client,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=750)
 item={'args':args,'seconds':round(time.monotonic()-start,3),'exit':r.returncode,'output_bytes':len(r.stdout),'memory_kB':mem()}
 (out/f'request{len(report["requests"])}.out').write_bytes(r.stdout)
 (out/f'request{len(report["requests"])}.err').write_bytes(r.stderr)
 report['requests'].append(item);(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(item),flush=True)
 return r
try:
 for _ in range(args.boot_timeout*5):
  if p.poll() is not None:raise RuntimeError('daemon exited')
  if 'ready on' in (out/'daemon.log').read_text():break
  time.sleep(0.2)
 else:raise RuntimeError('boot timeout')
 if ('(footprint;' in (out/'daemon.log').read_text()) != (args.mode=='footprint'):
  raise RuntimeError('startup selected the wrong daemon mode')
 report['boot_seconds']=round(time.monotonic()-timer,3);report['boot_memory_kB']=mem();print(json.dumps({k:v for k,v in report.items() if k!='requests'}),flush=True)
 r=cli(['workspace','new','bench','--base','head'])
 if r.returncode!=0:raise RuntimeError('workspace new failed')
 if cli(['workspace','status','bench']).returncode:raise RuntimeError('status failed')
 workspace=client/'ws/bench'
 edit=next((x for x in sorted(workspace.rglob('README*')) if x.is_file()),None)
 if edit is None:raise RuntimeError('no readme')
 with edit.open('ab') as f:f.write(b'\nC27-S4-P0 scratch daemon measurement.\n')
 report['edit']=str(edit.relative_to(workspace))
 if cli(['land','--agent','c27-s4-p0-bench','--intent','scratch Cove timing','bench']).returncode:raise RuntimeError('land failed')
 if cli(['workspace','status','bench']).returncode:raise RuntimeError('status failed')
 report['final_memory_kB']=mem()
finally:
 (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
 try:os.killpg(p.pid,signal.SIGTERM)
 except ProcessLookupError:pass
 try:p.wait(timeout=10)
 except subprocess.TimeoutExpired:
  os.killpg(p.pid,signal.SIGKILL);p.wait()
 stop.set();watcher.join(timeout=2)
 log.close()

if args.compare:
 reference=args.compare.resolve();bad=[];checks=0
 def equal(a,b):
  if not a.exists() or not b.exists():return False
  with a.open('rb') as fa,b.open('rb') as fb:
   while True:
    x=fa.read(1024*1024);y=fb.read(1024*1024)
    if x!=y:return False
    if not x:return True
 def files(base):
  return {str(q.relative_to(base)):q for q in base.rglob('*') if q.is_file() and '.mochi' not in q.relative_to(base).parts}
 for i in range(4):
  for suffix in ['out','err']:
   name=f'request{i}.{suffix}';checks+=1
   if not equal(reference/name,out/name):bad.append(name)
 af=files(reference/'client/ws/bench');bf=files(out/'client/ws/bench')
 for name in sorted(af.keys()|bf.keys()):
  checks+=1
  if name not in af or name not in bf or not equal(af[name],bf[name]):bad.append(name)
 for name in ['objects','log']:
  checks+=1
  if not equal(reference/'store/.mochi'/name,out/'store/.mochi'/name):bad.append('store/'+name)
 result={'checks':checks,'mismatches':len(bad),'differences':bad}
 (out/'differential.json').write_text(json.dumps(result,indent=2)+'\n')
 print('checks',checks,'mismatches',len(bad),flush=True)
 raise SystemExit(bool(bad))
