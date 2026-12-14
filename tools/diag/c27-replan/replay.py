"""Private production-copy forced replan arm. No production HTTP requests."""
import argparse, concurrent.futures, hashlib, http.client, json, os
from pathlib import Path
import re, shutil, signal, socket, subprocess, threading, time
p=argparse.ArgumentParser();p.add_argument('binary',type=Path);p.add_argument('seed',type=Path);p.add_argument('requests',type=Path);p.add_argument('out',type=Path);p.add_argument('--discard',action='store_true');p.add_argument('--fork-trace',action='store_true');o=p.parse_args()
o.binary=o.binary.resolve();o.seed=o.seed.resolve();o.out=o.out.resolve();o.requests=o.requests.resolve()
assert not o.out.exists() and o.seed != o.out and o.seed not in o.out.parents
o.out.mkdir();(o.out/'.mochi').mkdir()
for n in ('objects','log'):
 subprocess.run(['cp','--reflink=auto',str(o.seed/'.mochi'/n),str(o.out/'.mochi'/n)],check=True)
shutil.copy2(o.seed/'.mochi-flags',o.out/'.mochi-flags')
(o.out/'token').write_text('private-replan-probe\n')
with socket.socket() as s:s.bind(('127.0.0.1',0));port=s.getsockname()[1]
args=[str(o.binary),'serve','--port',str(port),'--hot','--token-file',str(o.out/'token'),'--plan-pool','2','--land-hard-ms','1800000']
if o.discard:args+=['--no-replan-reuse']
seed_hashes={n:hashlib.file_digest((o.seed/'.mochi'/n).open('rb'),'sha256').hexdigest() for n in ('objects','log')}
r={'seed_sha256':seed_hashes,'args':args,'binary_sha256':hashlib.sha256(o.binary.read_bytes()).hexdigest(),'requests':{},'peaks':{},'private_peaks':{}}
stop=threading.Event()
def sample(root):
 known={root}
 while not stop.wait(.1):
  for pid in list(known):
   try:
    proc=Path('/proc')/str(pid)
    for t in (proc/'task').iterdir():known.update(map(int,(t/'children').read_text().split()))
    st=(proc/'status').read_text()
    if re.search(r'^State:\s+Z',st,re.M):continue
    m=re.search(r'^VmHWM:\s+(\d+) kB',st,re.M)
    if m:r['peaks'][str(pid)]=max(r['peaks'].get(str(pid),0),int(m[1]))
    if o.fork_trace:
     smaps=(proc/'smaps_rollup').read_text()
     private=sum(int(x) for x in re.findall(r'^Private_(?:Clean|Dirty):\s+(\d+) kB',smaps,re.M))
     r['private_peaks'][str(pid)]=max(r['private_peaks'].get(str(pid),0),private)
   except (FileNotFoundError,ProcessLookupError,PermissionError):pass
def post(name):
 body=(o.requests/(name+'.bin')).read_bytes();start=time.monotonic()
 c=http.client.HTTPConnection('127.0.0.1',port,timeout=1800)
 try:
  c.request('POST','/api/v1',body,{'Authorization':'Bearer private-replan-probe','Content-Type':'application/octet-stream'})
  resp=c.getresponse();data=resp.read();status=resp.status
 finally:c.close()
 (o.out/(name+'.response.bin')).write_bytes(data)
 item={'http':status,'seconds':round(time.monotonic()-start,3),'reply_bytes':len(data),'request_sha256':hashlib.sha256(body).hexdigest(),'reply_sha256':hashlib.sha256(data).hexdigest()};r['requests'][name]=item;print(name,json.dumps(item),flush=True)
 assert status==200
 assert b'landed\n' in data, 'request was answered but did not land'
log=o.out/'daemon.log';start=time.monotonic()
with log.open('wb') as stream:
 traceargs=['strace','-f','-T','-ttt','-e','trace=clone,clone3,fork,vfork','-o',str(o.out/'fork.trace'),*args] if o.fork_trace else args
 d=subprocess.Popen(traceargs,cwd=o.out,stdout=stream,stderr=stream,start_new_session=True,env={**os.environ,'LEAN_NUM_THREADS':'6'});r['daemon_pid']=d.pid
 monitor=threading.Thread(target=sample,args=(d.pid,),daemon=True);monitor.start()
 try:
  while 'ready on' not in log.read_text():
   assert d.poll() is None,log.read_text();assert time.monotonic()-start<300,'boot timeout';time.sleep(.1)
  r['boot_ready_s']=time.monotonic()-start
  daemon=Path('/proc')/str(d.pid)
  if o.fork_trace:
   children=(daemon/'task'/str(d.pid)/'children').read_text().split()
   assert len(children)==1,children
   daemon=Path('/proc')/children[0]
   r['ready_status']=(daemon/'status').read_text()
   r['ready_smaps']=(daemon/'smaps_rollup').read_text()
  print('ready',round(time.monotonic()-start,3),flush=True)
  with concurrent.futures.ThreadPoolExecutor(2) as ex:
   a=ex.submit(post,'A');time.sleep(.5);b=ex.submit(post,'B');a.result();b.result()
  text=log.read_text();print('\n'.join(l for l in text.splitlines() if 'attempt kind=' in l or 'request kind=' in l),flush=True)
  assert re.search(r'replanned=1',text),'did not force a replan'
  r['ok']=True
 finally:
  try:os.killpg(d.pid,signal.SIGTERM)
  except ProcessLookupError:pass
  try:d.wait(timeout=10)
  except subprocess.TimeoutExpired:os.killpg(d.pid,signal.SIGKILL);d.wait()
  stop.set();monitor.join(2);r['elapsed_s']=round(time.monotonic()-start,3);r['peak_kib']=max(r['peaks'].values(),default=0)
  for n in ('objects','log'):r[n+'_sha256']=hashlib.file_digest((o.out/'.mochi'/n).open('rb'), 'sha256').hexdigest()
  (o.out/'result.json').write_text(json.dumps(r,indent=2)+'\n');print('result',json.dumps(r),flush=True)
