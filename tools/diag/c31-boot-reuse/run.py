"""Boot one private reflink copy, record phases/RSS, optionally compare read bytes."""
import argparse, hashlib, http.client, json, os, re, signal, socket, subprocess, time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('binary',type=Path);p.add_argument('seed',type=Path);p.add_argument('out',type=Path)
p.add_argument('--in-process',action='store_true',help='use the existing in-process reply mode for copy comparisons')
p.add_argument('--pulls',action='store_true',help='compare full clone, current-prefix pull, and divergent-prefix replies')
p.add_argument('--ready-timeout',type=float,default=900,help='seconds allowed for boot, before read probes')
p.add_argument('--aux',type=Path);p.add_argument('--loaded',action='store_true');p.add_argument('--queries',action='store_true')
a=p.parse_args();assert a.ready_timeout>0,'ready timeout must be positive'
binary=a.binary.resolve();out=a.out.resolve();seed=a.seed.resolve()
out.mkdir(exist_ok=False);store=out/'store';(store/'.mochi').mkdir(parents=True)
def clone(src,dst):subprocess.run(['cp','--reflink=always','-a',str(src),str(dst)],check=True)
for name in ['objects','log']:clone(seed/'.mochi'/name,store/'.mochi'/name)
if a.aux:clone(a.aux.resolve(),store/'.mochi/footprint')
if (seed/'.mochi-flags').exists():clone(seed/'.mochi-flags',store/'.mochi-flags')
def digest(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
result={'binary':str(binary),'sha256':digest(binary),'mode':'loaded' if a.loaded else 'mapped','store_sha256':{n:digest(store/'.mochi'/n) for n in ['objects','log']},'phases':[],'queries':{}}
with socket.socket() as s:s.bind(('127.0.0.1',0));port=s.getsockname()[1]
args=[str(binary),'serve','--port',str(port),'--hot','--plan-pool','2','--no-mapped' if a.loaded else '--footprint']
if a.in_process:args.append('--plan-in-process')
result['in_process']=a.in_process
result['ready_timeout_s']=a.ready_timeout
env={**os.environ,'LEAN_NUM_THREADS':'6'}
for key in ['MOCHI_TOKEN','MOCHI_REMOTE','MOCHID_FOOTPRINT']:env.pop(key,None)
log=out/'daemon.log';start=time.monotonic();seen=0
result['start_loadavg']=Path('/proc/loadavg').read_text().split()[:3]
with log.open('wb') as stream:
 d=subprocess.Popen(args,cwd=store,env=env,stdout=stream,stderr=stream,start_new_session=True)
 try:
  while True:
   assert d.poll() is None,log.read_text()
   assert time.monotonic()-start<a.ready_timeout,'boot deadline'
   lines=log.read_text().splitlines()
   for line in lines[seen:]:
    if 'footprint' in line or 'ready on' in line:
     result['phases'].append({'elapsed_s':round(time.monotonic()-start,3),'line':line})
   seen=len(lines)
   if any('ready on' in l for l in lines):break
   time.sleep(.03)
  result['boot_ready_s']=time.monotonic()-start
  result['ready_loadavg']=Path('/proc/loadavg').read_text().split()[:3]
  stat=Path('/proc',str(d.pid),'stat').read_text().rsplit(')',1)[1].split()
  result['boot_cpu_s']=(int(stat[11])+int(stat[12]))/os.sysconf('SC_CLK_TCK')
  status=Path('/proc',str(d.pid),'status').read_text()
  assert not re.search(r'^State:\s+Z',status,re.M)
  result['ready_kib']={k:int(v) for k,v in re.findall(r'^(VmRSS|VmHWM|RssAnon|RssFile):\s+(\d+) kB',status,re.M)}
  print('ready',round(result['boot_ready_s'],3),result['ready_kib'],flush=True)
  if a.queries:
   for name,q in [('files','files'),('changes','changes'),('raw','raw/README.md')]:
    c=http.client.HTTPConnection('127.0.0.1',port,timeout=180)
    try:c.request('GET','/api/forge/'+q);r=c.getresponse();body=r.read();code=r.status
    finally:c.close()
    assert code==200,(q,code)
    (out/(name+'.response')).write_bytes(body)
    result['queries'][name]={'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest(),'http':code,'headers':r.getheaders()}
  if a.pulls:
   # Remote.Wire: version 3; pull tag 1; LEB128 naturals and length-prefixed bytes.
   def nat(n):
    buf=bytearray()
    while n>=128:buf.append(n%128+128);n//=128
    buf.append(n);return bytes(buf)
   def blob(b):return nat(len(b))+b
   def decode_nat(b,i):
    n=0;shift=0
    while True:
     x=b[i];i+=1;n+=(x&127)<<shift
     if x<128:return n,i
     shift+=7
   def decode_blob(b,i):
    n,i=decode_nat(b,i);end=i+n
    assert end<=len(b),'truncated protocol bytes'
    return b[i:end],end
   ob=(store/'.mochi/objects').read_bytes();lb=(store/'.mochi/log').read_bytes()
   for name,n,h,logpart in [
     ('clone',0,hashlib.sha256(b'').digest(),b''),
     ('current-prefix-pull',len(ob),hashlib.sha256(ob).digest(),b''),
     ('divergent-pull',len(ob),bytes(32),b'')]:
    req=b'\x03'+nat(1)+nat(n)+blob(h)+blob(logpart)
    c=http.client.HTTPConnection('127.0.0.1',port,timeout=180)
    try:
     c.request('POST','/api/v1/read',req,{'Content-Type':'application/octet-stream'})
     r=c.getresponse();body=r.read();code=r.status
    finally:c.close()
    (out/(name+'.response')).write_bytes(body)
    assert code==200,(name,code,body[:160])
    assert body[0]==3
    tag,i=decode_nat(body,1)
    if name=='divergent-pull':
     assert tag==2
     msg,i=decode_blob(body,i)
     assert b'not a prefix' in msg
    else:
     assert tag==1
     oo,i=decode_blob(body,i);ll,i=decode_blob(body,i)
     assert oo==(ob if name=='clone' else b'') and ll==lb
    assert i==len(body),'trailing protocol bytes'
    result['queries'][name]={'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest(),'http':code,'headers':r.getheaders()}
    print('reply',name,code,len(body),flush=True)
  result['ok']=True
 finally:
  try:
   final_stat=Path('/proc',str(d.pid),'stat').read_text().rsplit(')',1)[1].split()
   result['cpu_at_stop_s']=(int(final_stat[11])+int(final_stat[12]))/os.sysconf('SC_CLK_TCK')
   final_status=Path('/proc',str(d.pid),'status').read_text()
   result['kib_at_stop']={k:int(v) for k,v in re.findall(r'^(VmRSS|VmHWM|RssAnon|RssFile):\s+(\d+) kB',final_status,re.M)}
  except OSError:pass
  try:os.killpg(d.pid,signal.SIGTERM)
  except ProcessLookupError:pass
  try:d.wait(timeout=5)
  except subprocess.TimeoutExpired:os.killpg(d.pid,signal.SIGKILL);d.wait()
  result['elapsed_s']=time.monotonic()-start
  result['after_sha256']={n:digest(store/'.mochi'/n) for n in ['objects','log']}
  result['store_unchanged']=result['after_sha256']==result['store_sha256']
  (out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
  print('result',str(out/'result.json'),flush=True)
assert result['store_unchanged']
