#!/usr/bin/env python3
"""Refresh's original file/dir failure, expanded to edits and recovery.
All writes and daemon activity use private temporary repositories only.
"""
from pathlib import Path
import argparse, subprocess, tempfile, os, json, socket, time, urllib.request, hashlib
p=argparse.ArgumentParser();p.add_argument('--bin',type=Path,default=Path(__file__).resolve().parents[2]/'spec/.lake/build/bin');p.add_argument('--out',type=Path);p.add_argument('--arms',nargs='+',default=['local','mapped','remote']);opts=p.parse_args()
m=opts.bin.resolve()/'mochi';d=opts.bin.resolve()/'mochid';rows=[]
env={k:v for k,v in os.environ.items() if not k.startswith(('MOCHI_','MOCHID_'))};env.update(MOCHI_AUTO_UPGRADE='0',MOCHI_CAS='0',MOCHI_DISK_FLOOR='1G',LEAN_NUM_THREADS='6')
def observe(q):
 if q.is_symlink():return ('link',os.readlink(q).encode())
 if q.is_file():return ('exe' if q.stat().st_mode&0o111 else 'plain',q.read_bytes())
 return None
def put(q,b,kind='plain'):
 q.parent.mkdir(parents=True,exist_ok=True)
 if q.is_file() or q.is_symlink():q.unlink()
 if kind=='link':q.symlink_to(b)
 else:q.write_bytes(b.encode() if isinstance(b,str) else b);q.chmod(0o755 if kind=='exe' else 0o644)
def files(root):
 out=[]
 if not root.exists():return out
 for base,dirs,names in os.walk(root,followlinks=False):
  for n in dirs[:]:
   q=Path(base)/n
   if q.is_symlink():out.append(q);dirs.remove(n)
  out += [Path(base)/n for n in names]
 return out
for arm in opts.arms:
 for direction in ['file-dir','dir-file']:
  with tempfile.TemporaryDirectory(prefix='mochi-structural-') as tmp:
   t=Path(tmp);repo=t/'repo';repo.mkdir();src=t/'src';src.mkdir();outside=t/'outside';outside.mkdir();put(outside/'untouched','outside sentinel\n')
   basepath='structure' if direction=='file-dir' else 'structure/child';put(src/basepath,'base bytes\n');put(src/'own.txt','own base\n');put(src/'other.txt','old main\n')
   flags=['--no-mapped'] if arm=='local' else ['--mapped'] if arm=='mapped' else [];remote=arm=='remote';client=t/'client' if remote else repo;client.mkdir(exist_ok=True);daemon=None;log=None;transcript=[]
   def run(words,check=True):
    is_setup=words[0] in ['init','snapshot'];args=[] if is_setup else ['--json',*flags]+(['--remote',url] if remote else [])
    cp=subprocess.run([str(m),*words,*args],cwd=repo if is_setup else client,env=env,capture_output=True,text=True,timeout=120)
    transcript.append(dict(args=words,exit=cp.returncode,stdout=cp.stdout,stderr=cp.stderr))
    if check:assert cp.returncode==0,(arm,direction,transcript[-1])
    return cp
   try:
    run(['init']);run(['snapshot','--agent','setup',str(src)])
    if remote:
     with socket.socket() as sock:sock.bind(('127.0.0.1',0));port=sock.getsockname()[1]
     url='http://127.0.0.1:'+str(port);token=t/'token';token.write_text('private-structural-fixture\n');env['MOCHI_TOKEN']='private-structural-fixture'
     log=(t/'daemon.log').open('w');daemon=subprocess.Popen([str(d),'serve','--hot','--port',str(port),'--token-file',str(token)],cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT)
     deadline=time.monotonic()+30
     while True:
      assert daemon.poll() is None,'private daemon exited'
      try:
       with urllib.request.urlopen(url+'/api',timeout=1) as response:response.read()
       break
      except Exception:
       if time.monotonic()>deadline:raise
       time.sleep(.05)
    expected={};names=['clean','own-bytes','own-mode','own-link','ignored']+(['new-child-conflict'] if direction=='dir-file' else [])
    for name in [*names,'writer']:run(['workspace','new',name,'--base','head'])
    for name in names:
     v=client/'ws'/name;expected[name]={}
     if name=='own-bytes':put(v/basepath,'own edited bytes\n','exe');expected[name][basepath]=observe(v/basepath)
     if name=='own-mode':(v/basepath).chmod(0o755);expected[name][basepath]=observe(v/basepath)
     if name=='own-link':put(v/basepath,str(outside),'link');expected[name][basepath]=observe(v/basepath)
     if name in ['ignored','new-child-conflict'] and direction=='dir-file':
      put(v/'structure/.lake/deep/ignored','ignored binary\x00\xff');put(v/'structure/.lake/ignored-link',str(outside),'link')
      for rel in ['structure/.lake/deep/ignored','structure/.lake/ignored-link']:expected[name][rel]=observe(v/rel)
     if name=='new-child-conflict':
      put(v/'structure/new-own','untracked own\n','exe');expected[name]['structure/new-own']=observe(v/'structure/new-own')
     if name!='clean':put(v/'own.txt','unrelated own bytes\n','exe');expected[name]['own.txt']=observe(v/'own.txt')
    writer=client/'ws/writer';q=writer/'structure'
    if direction=='file-dir':q.unlink();q.mkdir();put(q/'child','incoming child\n')
    else:(q/'child').unlink();q.rmdir();put(q,'incoming file\n')
    put(writer/'other.txt','new main\n');run(['land','--agent','writer','--intent','structural repro','writer'])
    incoming='structure/child' if direction=='file-dir' else 'structure';incoming_expected=observe(writer/incoming)
    for name in names:
     v=client/'ws'/name;before=(v/'.mochi/base').read_bytes()
     if name=='new-child-conflict':
      # Adding a tracked child on a removed inode is an existing genuine tree
      # conflict, not an IO failure. Its precise refusal must preserve all work.
      user_before={str(q.relative_to(v)):observe(q) for q in files(v) if '.mochi' not in q.relative_to(v).parts}
      meta_before={f:(v/'.mochi'/f).read_bytes() if (v/'.mochi'/f).exists() else None for f in ['base','modes','reads','start','created']}
      reply=run(['refresh',name],False);j=json.loads(reply.stdout)
      assert reply.returncode==3 and j['conflicts']==['(the directory tree)'] and 'conflict with main' in j['error'],(arm,direction,name,reply.stdout,reply.stderr)
      assert user_before=={str(q.relative_to(v)):observe(q) for q in files(v) if '.mochi' not in q.relative_to(v).parts}
      assert meta_before=={f:(v/'.mochi'/f).read_bytes() if (v/'.mochi'/f).exists() else None for f in meta_before}
      rows.append(dict(arm=arm,direction=direction,victim=name,genuine_tree_conflict_refused=True,workspace_and_five_metadata_unchanged=True));print(arm,direction,name,'PASS refusal unchanged',flush=True)
      continue
     reply=run(['refresh',name]);copies=files(v/'.mochi/conflicts');found={} 
     assert observe(v/incoming)==incoming_expected,(arm,direction,name,'missing incoming',reply.stdout,reply.stderr)
     assert (v/'other.txt').read_text()=='new main\n'
     assert (v/'.mochi/base').read_bytes()!=before
     for rel,state in expected[name].items():
      matches=[str(q.relative_to(v)) for q in [v/rel,*copies] if observe(q)==state]
      assert matches,(arm,direction,name,rel,state,[(str(q),observe(q)) for q in copies],reply.stdout,reply.stderr)
      found[rel]=matches
     # Obstructions really are retained intact, even when they were clean.
     oldcopies=[q for q in copies if observe(q)==('plain',b'base bytes\n')]
     if name=='clean':assert oldcopies,(arm,direction,'no displaced baseline recovery')
     # Repeated refresh must keep the first recovery byte-for-byte and mode-for-mode.
     recovered_before={str(q.relative_to(v)):observe(q) for q in copies}
     run(['refresh',name])
     assert all(observe(v/rel)==state for rel,state in recovered_before.items())
     assert observe(v/incoming)==incoming_expected
     assert (outside/'untouched').read_text()=='outside sentinel\n' and sorted(q.name for q in outside.iterdir())==['untouched']
     row=dict(arm=arm,direction=direction,victim=name,preserved=found,recovery_count=len(copies),repeat_pass=True,external_unchanged=True,stderr=reply.stderr)
     rows.append(row);print(arm,direction,name,'PASS',len(found),'own entries preserved',flush=True)
   except Exception:
    print(json.dumps(transcript[-6:],indent=2),flush=True);raise
   finally:
    if daemon:
     daemon.terminate()
     try:daemon.wait(timeout=10)
     except subprocess.TimeoutExpired:daemon.kill();daemon.wait()
    if log:log.close()
result={'pass':True,'cases':rows,'private_stores_only':True,'client_sha256':hashlib.sha256(m.read_bytes()).hexdigest(),'daemon_sha256':hashlib.sha256(d.read_bytes()).hexdigest()}
if opts.out:opts.out.write_text(json.dumps(result,indent=2)+'\n')
print('structural refresh:',len(rows),'passed, zero lost entries',flush=True)
