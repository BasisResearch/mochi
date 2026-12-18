import argparse,hashlib,json,os,pathlib,signal,shutil,socket,subprocess,threading,time
p=argparse.ArgumentParser();p.add_argument('binary',type=pathlib.Path);p.add_argument('client',type=pathlib.Path);p.add_argument('seed',type=pathlib.Path);p.add_argument('out',type=pathlib.Path);p.add_argument('--boot-rows-max',type=int);p.add_argument('--warm-flags',type=pathlib.Path);p.add_argument('--boot-only',action='store_true');p.add_argument('--base',default='head');p.add_argument('--perf',action='store_true');p.add_argument('--land',action='store_true');a=p.parse_args()
binary=a.binary.resolve();client=a.client.resolve();seed=a.seed.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
store=out/'store';(store/'.mochi').mkdir(parents=True);clients=out/'clients';clients.mkdir()
def digest(f):
 with f.open('rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
source={n:digest(seed/'.mochi'/n) for n in ['objects','log']}
for n in source:shutil.copyfile(seed/'.mochi'/n,store/'.mochi'/n)
if a.warm_flags is not None:shutil.copyfile(a.warm_flags,store/'.mochi-flags')
with socket.socket() as s:s.bind(('127.0.0.1',0));port=s.getsockname()[1]
url=f'http://127.0.0.1:{port}';env=dict(os.environ,LEAN_NUM_THREADS='6',MOCHI_DISK_FLOOR='1G',MOCHI_TEST_EXPORT='0')
for k in ['MOCHI_REMOTE','MOCHI_TOKEN','MOCHID_FOOTPRINT','MOCHI_FOOTPRINT','MOCHI_AUTO_UPGRADE','MOCHID_FLAGS']:env.pop(k,None)
args=[str(binary),'serve','--no-mapped','--hot','--plan-pool','1','--port',str(port)]
if a.boot_rows_max is not None:args += ['--boot-rows-max',str(a.boot_rows_max)]
result={'binary':str(binary),'sha256':digest(binary),'source':source,'args':args,'phases':{}};phase=['boot'];start=time.monotonic();stop=threading.Event()
log=(out/'daemon.log').open('wb');d=subprocess.Popen(args,cwd=store,env=env,stdout=log,stderr=log,start_new_session=True)
mem=(out/'memory.jsonl').open('w')
def sample():
 while not stop.is_set():
  try:
   ids=set()
   for f in pathlib.Path(f'/proc/{d.pid}/task').glob('*/children'):
    try:ids.update(map(int,f.read_text().split()))
    except OSError:pass
   for pid,kind in [(d.pid,'parent')]+[(x,'child') for x in ids]:
    try:
     fields={s.split(':')[0]:int(s.split()[1]) for s in pathlib.Path(f'/proc/{pid}/status').read_text().splitlines() if s.startswith(('VmRSS:','VmHWM:','RssAnon:','RssFile:'))}
     rec={'t':time.monotonic()-start,'phase':phase[0],'kind':kind,'pid':pid,**fields};mem.write(json.dumps(rec)+'\n');mem.flush()
     q=result['phases'].setdefault(phase[0],{})
     for k,v in fields.items():q[kind+'_'+k+'_kB']=max(q.get(kind+'_'+k+'_kB',0),v)
    except (OSError,ValueError):pass
  except OSError:pass
  stop.wait(.1)
t=threading.Thread(target=sample);t.start();perf=None
try:
 if a.perf:perf=subprocess.Popen(['perf','record','-F','49','-g','--call-graph','dwarf,8192','-p',str(d.pid),'-o',str(out/'perf.data')],stdout=(out/'perf.log').open('wb'),stderr=subprocess.STDOUT)
 for _ in range(6000):
  if d.poll() is not None:raise RuntimeError('daemon exited')
  if 'ready on 127.0.0.1:' in (out/'daemon.log').read_text(errors='replace'):break
  time.sleep(.1)
 else:raise TimeoutError('boot')
 result['boot_seconds']=time.monotonic()-start
 print('ready',result['boot_seconds'],flush=True)
 if (store/'.mochi-flags').exists():shutil.copyfile(store/'.mochi-flags',out/'at-ready.flags')
 for label,cmd in ([] if a.boot_only else [('workspace-new',['workspace','new','probe','--base',a.base]),('first-refresh',['refresh','probe','--json'])] + ([('land',['land','--agent','flags-probe','--intent','Private flags cache probe','probe']),('post-land-refresh',['refresh','probe','--json'])] if a.land else [])):
  if label=='land':
   f=clients/'ws/probe/README.md';f.write_bytes(f.read_bytes()+b'\n<!-- private flags probe -->\n')
  phase[0]=label;t0=time.monotonic()
  with (out/(label+'.out')).open('wb') as so,(out/(label+'.err')).open('wb') as se:
   r=subprocess.run([str(client),*cmd,'--remote',url],cwd=clients,env=env,stdout=so,stderr=se,timeout=660)
  result[label]={'seconds':time.monotonic()-t0,'exit':r.returncode};print(label,result[label],flush=True)
  if r.returncode:raise RuntimeError(label+' failed')
 phase[0]='idle';time.sleep(.5)
 result['flags_bytes']=(store/'.mochi-flags').stat().st_size if (store/'.mochi-flags').exists() else None
 result['store_after']={n:digest(store/'.mochi'/n) for n in source};result['source_unchanged']=source=={n:digest(seed/'.mochi'/n) for n in source}
finally:
 if perf is not None:
  perf.send_signal(signal.SIGINT)
  try:perf.wait(timeout=10)
  except subprocess.TimeoutExpired:perf.kill();perf.wait()
 os.killpg(d.pid,signal.SIGTERM)
 try:d.wait(timeout=10)
 except subprocess.TimeoutExpired:os.killpg(d.pid,signal.SIGKILL);d.wait()
 stop.set();t.join();mem.close();log.close();(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
