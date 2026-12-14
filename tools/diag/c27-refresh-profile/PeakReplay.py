#!/usr/bin/env python3
"""One immutable head804 full-checkout refresh, exclusively in a new private directory."""
import argparse,hashlib,json,os,pathlib,resource,shutil,socket,subprocess,threading,time
p=argparse.ArgumentParser()
p.add_argument('binary',type=pathlib.Path)
p.add_argument('seed',type=pathlib.Path)
p.add_argument('fixture',type=pathlib.Path)
p.add_argument('cli',type=pathlib.Path)
p.add_argument('out',type=pathlib.Path)
p.add_argument('--warm-flags',type=pathlib.Path)
a=p.parse_args()
out=a.out.resolve()
if out.exists():raise SystemExit('output exists')
store=out/'store';clients=out/'clients';(store/'.mochi').mkdir(parents=True);(clients/'ws').mkdir(parents=True)
for f in ['objects','log']:shutil.copyfile(a.seed/'.mochi'/f,store/'.mochi'/f)
shutil.copytree(a.fixture,clients/'ws/enum-refresh')
if a.warm_flags:shutil.copyfile(a.warm_flags,store/'.mochi-flags')
with socket.socket() as s:s.bind(('127.0.0.1',0));port=s.getsockname()[1]
url=f'http://127.0.0.1:{port}';env=dict(os.environ,LEAN_NUM_THREADS='6',MOCHI_DISK_FLOOR='1G',MOCHI_TYPED_RESOLVE='0')
for k in ['MOCHI_REMOTE','MOCHI_TOKEN','MOCHI_LEANFACTS','MOCHID_FOOTPRINT']:env.pop(k,None)
binary=a.binary.resolve();cli=a.cli.resolve()
phase=['boot'];phase_peaks={};started=time.monotonic()
summary={'binary':str(binary),'sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'head':804,'base':804,'reads':0,'url':url,'warm_flags':bool(a.warm_flags)}
with (out/'daemon.log').open('wb') as log:
 d=subprocess.Popen([str(binary),'serve','--port',str(port),'--hot','--plan-pool','1','--land-hard-ms','1800000'],cwd=store,env=env,stdout=log,stderr=subprocess.STDOUT)
 stop=threading.Event();peak={'parent_rss_kb':0,'child_rss_kb':0,'parent_private_kb':0,'child_private_kb':0}
 samples=(out/'memory.jsonl').open('w')
 def sample():
  while not stop.is_set():
   try:
    children=set()
    for f in pathlib.Path(f'/proc/{d.pid}/task').glob('*/children'):
     try:children.update(map(int,f.read_text().split()))
     except OSError:pass
    for pid,kind in [(d.pid,'parent')]+[(q,'child') for q in children]:
     try:
      status=pathlib.Path(f'/proc/{pid}/status').read_text().splitlines()
      fields={s.split(':')[0]:int(s.split()[1]) for s in status if s.startswith(('VmRSS:','VmHWM:'))}
      rss=max(fields.values())
      private=sum(int(s.split()[1]) for s in pathlib.Path(f'/proc/{pid}/smaps_rollup').read_text().splitlines() if s.startswith(('Private_Clean:','Private_Dirty:')))
      q=phase_peaks.setdefault(phase[0],{})
      for field,value in [('rss',fields['VmRSS']),('hwm',fields['VmHWM']),('private',private)]:q[kind+'_'+field+'_kb']=max(q.get(kind+'_'+field+'_kb',0),value)
      samples.write(json.dumps(dict(t=time.monotonic()-started,phase=phase[0],kind=kind,pid=pid,rss=fields['VmRSS'],hwm=fields['VmHWM'],private=private))+'\n');samples.flush()
      peak[kind+'_rss_kb']=max(peak[kind+'_rss_kb'],rss);peak[kind+'_private_kb']=max(peak[kind+'_private_kb'],private)
     except (OSError,ValueError):pass
   except OSError:pass
   stop.wait(.5)
 (out/'inputs.json').write_text(json.dumps(summary,indent=2)+'\n')
 t=threading.Thread(target=sample);t.start()
 try:
  for _ in range(3600):
   if d.poll() is not None:raise RuntimeError('daemon exited before ready')
   txt=(out/'daemon.log').read_text(errors='replace')
   if 'ready on 127.0.0.1:' in txt:break
   time.sleep(.5)
  else:raise TimeoutError('boot')
  summary['startup_elapsed_s']=time.monotonic()-started
  phase[0]='refresh'
  print('ready',flush=True)
  start=time.monotonic()
  with (out/'reply.json').open('wb') as so,(out/'client.err').open('wb') as se:
   c=subprocess.run([str(cli),'refresh','enum-refresh','--json','--remote',url],cwd=clients,env=env,stdout=so,stderr=se,timeout=1810)
  summary.update(client_seconds=time.monotonic()-start,client_exit=c.returncode,**peak)
  data=json.loads((out/'reply.json').read_text());summary['receipt']={k:data.get(k) for k in ['ok','from','base','exit','error']}
  summary['receipt_counts']={k:len(data.get(k,[])) for k in ['changed','also_changed','conflicted','open']}
  summary['store_after']={f:hashlib.sha256((store/'.mochi'/f).read_bytes()).hexdigest() for f in ['objects','log']}
  if c.returncode != 0 or data.get('ok') is not True or data.get('exit') != 0:
   raise RuntimeError('the clean-base refresh must succeed; inspect reply.json and client.err')
  print(json.dumps(summary),flush=True)
 finally:
  d.terminate()
  try:d.wait(timeout=10)
  except subprocess.TimeoutExpired:d.kill();d.wait()
  stop.set();t.join()
  samples.close()
  summary.update(**peak,phase_peaks=phase_peaks)
  (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
