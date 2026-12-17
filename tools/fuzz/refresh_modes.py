#!/usr/bin/env python3
"""Whole-command mode preservation, local loaded/mapped and private hot daemon."""
from pathlib import Path
import argparse,tempfile
import subprocess,os,json,time,socket,urllib.request,hashlib,stat
ap=argparse.ArgumentParser();ap.add_argument('--bin',type=Path,default=Path(__file__).resolve().parents[2]/'spec/.lake/build/bin');ap.add_argument('--out',type=Path)
opts=ap.parse_args();m=opts.bin.resolve()/'mochi';d=opts.bin.resolve()/'mochid'
scratch=tempfile.TemporaryDirectory(prefix='mochi-refresh-modes-');root=Path(scratch.name)
env={k:v for k,v in os.environ.items() if not k.startswith(('MOCHI_','MOCHID_'))};env.update(MOCHI_AUTO_UPGRADE='0',MOCHI_CAS='0',LEAN_NUM_THREADS='6',MOCHI_DISK_FLOOR='1G')
rows=[]
def observed(f):
 if f.is_symlink():return {'mode':'link','bytes':os.readlink(f)}
 if f.is_file():return {'mode':'exe' if f.stat().st_mode&0o111 else 'plain','bytes':f.read_text()}
 return None
def put(f,b,mode='plain'):
 if f.is_symlink() or f.is_file():f.unlink()
 f.parent.mkdir(parents=True,exist_ok=True)
 if mode=='link':f.symlink_to(b)
 else:f.write_text(b);f.chmod(0o755 if mode=='exe' else 0o644)
for arm in ['local','mapped','remote']:
 t=root/arm;t.mkdir();repo=t/'repo';repo.mkdir();src=t/'src';src.mkdir()
 fs={'drop.sh':'echo drop\n','add.sh':'echo add\n','to-plain':'target.txt','to-link':'target.txt','main-exe':'echo main\n','main-plain':'echo main\n','main-link':'target.txt','main-file':'target.txt','byte-exe':'old exe\n','byte-plain':'old plain\n','byte-link':'target.txt','byte-unlink':'target.txt','removed':'saved removal\n','unchanged-link':'target.txt','target.txt':'untouched target\n','other.txt':'old\n'}
 for f,b in fs.items():put(src/f,b)
 transcript=[];p=None;log=None;remote=arm=='remote';client=t/'client' if remote else repo;client.mkdir(exist_ok=True)
 flags=['--mapped'] if arm=='mapped' else ['--no-mapped'] if arm=='local' else []
 def run(args,cwd=repo,remote=False,check=True):
  extra=[] if args[0] in ['init','snapshot'] else ['--json',*flags]+(['--remote',u] if remote else [])
  cp=subprocess.run([str(m),*args,*extra],cwd=cwd,env=env,capture_output=True,text=True,timeout=120)
  transcript.append(dict(args=args,remote=remote,exit=cp.returncode,stdout=cp.stdout,stderr=cp.stderr))
  if check:assert cp.returncode==0,(arm,args,cp.returncode,cp.stdout,cp.stderr)
  return cp
 try:
  run(['init']);run(['snapshot','--agent','setup',str(src)])
  if remote:
   with socket.socket() as sock:sock.bind(('127.0.0.1',0));port=sock.getsockname()[1]
   u='http://127.0.0.1:'+str(port);token=t/'token';token.write_text('private-fixture-token\n');env['MOCHI_TOKEN']='private-fixture-token'
   log=(t/'daemon.log').open('w');p=subprocess.Popen([str(d),'serve','--hot','--port',str(port),'--token-file',str(token)],cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT)
   deadline=time.monotonic()+30
   while True:
    assert p.poll() is None,'daemon exited'
    try:
     with urllib.request.urlopen(u+'/api',timeout=1) as response:response.read()
     break
    except Exception:
     if time.monotonic()>deadline:raise
     time.sleep(.05)
  run(['workspace','new','seed','--base','head'],client,remote)
  seed=client/'ws/seed'
  for f in ['drop.sh','main-plain','byte-plain']:(seed/f).chmod(0o755)
  for f in ['to-plain','main-file','byte-unlink','unchanged-link']:put(seed/f,'target.txt','link')
  run(['land','--agent','setup','--intent','seed modes','seed'],client,remote)
  for name in ['victim','writer']:run(['workspace','new',name,'--base','head'],client,remote)
  v=client/'ws/victim';writer=client/'ws/writer'
  # Local edits cover BOTH bit directions, BOTH kind directions and byte-only edits.
  (v/'drop.sh').chmod(0o644);(v/'add.sh').chmod(0o755)
  put(v/'to-plain','target.txt');put(v/'to-link','target.txt','link')
  put(v/'byte-exe','own exe bytes\n');put(v/'byte-plain','own plain bytes\n','exe')
  put(v/'byte-link','other.txt');put(v/'byte-unlink','other.txt','link')
  for f in ['removed']:(v/f).chmod(0o755)
  # Main changes only modes for byte-edited paths, and leaves local-mode paths alone.
  for f in ['main-exe','byte-exe']:(writer/f).chmod(0o755)
  for f in ['main-plain','byte-plain']:(writer/f).chmod(0o644)
  for f in ['main-link','byte-link']:put(writer/f,'target.txt','link')
  for f in ['main-file','byte-unlink']:put(writer/f,'target.txt')
  (writer/'removed').unlink()
  put(writer/'other.txt','new\n')
  expected={f:observed(v/f) for f in ['drop.sh','add.sh','to-plain','to-link','byte-exe','byte-plain','byte-link','byte-unlink','removed']}
  main={f:observed(writer/f) for f in ['main-exe','main-plain','main-link','main-file','unchanged-link','target.txt','other.txt']}
  run(['land','--agent','writer','--intent','incoming modes and structure','writer'],client,remote)
  before_modes=(v/'.mochi/modes').read_text();before_base=(v/'.mochi/base').read_text()
  reply=run(['refresh','victim'],client,remote)
  copies=lambda:[f for f in (v/'.mochi/conflicts').rglob('*') if f.is_file() or f.is_symlink()] if (v/'.mochi/conflicts').exists() else []
  found={}
  for f,state in expected.items():
   candidates=[v/f,*copies()]
   match=[str(q.relative_to(v)) for q in candidates if observed(q)==state]
   assert match,(arm,f,state,observed(v/f),[(str(q),observed(q)) for q in copies()],reply.stdout,reply.stderr)
   found[f]=match
  for f,state in main.items():assert observed(v/f)==state,(arm,f,state,observed(v/f))
  assert (v/'.mochi/base').read_text()!=before_base
  assert (v/'.mochi/modes').read_text()!=before_modes
  # Repeating refresh must preserve a surviving link target and local edits.
  again=run(['refresh','victim'],client,remote)
  for f in ['drop.sh','add.sh','to-plain','to-link','byte-exe','byte-plain','byte-link','byte-unlink']:
   assert observed(v/f)==expected[f],(arm,'repeat',f,observed(v/f),expected[f])
  assert observed(v/'unchanged-link')==main['unchanged-link']
  assert observed(v/'target.txt')==main['target.txt']
  # Failed read-only preflight must not execute any refresh or mode operations.
  prior={f:observed(v/f) for f in ['drop.sh','to-link','target.txt']};meta=(v/'.mochi/base').read_bytes()
  bad=run(['refresh','victim','--remote','http://127.0.0.1:1'],client,False,False)
  assert bad.returncode!=0 and prior=={f:observed(v/f) for f in prior} and meta==(v/'.mochi/base').read_bytes()
  row={'arm':arm,'preserved':found,'untouched_main':main,'repeat_pass':True,'refused_preflight_unchanged':True,'reply':reply.stdout,'stderr':reply.stderr}
  rows.append(row);print(arm,'PASS',len(expected),'protected,',len(main),'main, repeat and failed preflight',flush=True)
 finally:
  if p:
   p.terminate()
   try:p.wait(timeout=10)
   except subprocess.TimeoutExpired:p.kill();p.wait()
  if log:log.close()
  (t/'transcript.json').write_text(json.dumps(transcript,indent=2)+'\n')
result=json.dumps({'client_sha256':hashlib.sha256(m.read_bytes()).hexdigest(),'daemon_sha256':hashlib.sha256(d.read_bytes()).hexdigest(),'arms':rows,'private_stores_only':True},indent=2)+'\n'
if opts.out:opts.out.write_text(result)
scratch.cleanup()
