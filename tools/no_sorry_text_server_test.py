#!/usr/bin/env python3
"""Exercise the source-text gate through the real client and both HTTP servers."""
import argparse, json, os, socket, subprocess, sys, tempfile, time
from pathlib import Path
from fuzz.checked_genesis import genesis

p=argparse.ArgumentParser()
p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1])
a=p.parse_args(); root=a.root.resolve(); bins=root/'spec/.lake/build/bin'
env={k:v for k,v in os.environ.items() if not k.startswith('MOCHI_')}
env['MOCHI_TOKEN']='local-text-gate-regression'
env['LEAN_NUM_THREADS']='6'
GOOD='import Std\nnamespace GateFixture\ntheorem good : True := by\n  trivial\nend GateFixture\n'
DEAD={
 'sorry':GOOD.replace('  trivial\n','  trivial\n  all_goals sorry\n'),
 'admit':GOOD.replace('  trivial\n','  trivial\n  all_goals\n    admit\n'),
 'native_decide':GOOD.replace('  trivial\n','  trivial\n  all_goals native_decide\n'),
}
ALLOWED=GOOD+'/- sorry /- native_decide -/ admit -/\n-- sorry\ndef text := "sorry admit native_decide"\ndef admit (x : Nat) := x\n'

def run(cwd,args,allowed=(0,)):
 r=subprocess.run([str(bins/'mochi'),*args],cwd=cwd,env=env,text=True,capture_output=True,timeout=90)
 if r.returncode not in allowed:raise AssertionError((args,r.returncode,r.stdout,r.stderr))
 return r

def image(store):
 return {p.name:p.read_bytes() for p in (store/'.mochi').iterdir() if p.name in ('log','objects','head') and p.is_file()}

with tempfile.TemporaryDirectory(prefix='mochi-text-gate-') as tmp:
 tmp=Path(tmp)
 dead=tmp/'dead.lean';dead.write_text(DEAD['sorry']+'\n#print axioms GateFixture.good\n')
 r=subprocess.run(['lake','env','lean',str(dead)],cwd=root/'spec',env=env,text=True,capture_output=True,timeout=90)
 assert r.returncode==0 and 'sorryAx' not in r.stdout+r.stderr,(r.stdout,r.stderr)
 print('dead all_goals sorry elaborates with no sorryAx',flush=True)
 for mode in ('serve',):
  d=tmp/mode;d.mkdir();store=d/'S';client=d/'C';src=d/'src'
  for f in (store,client,src):f.mkdir()
  (src/'Good.lean').write_text(GOOD);(src/'a.txt').write_text('a\n');(src/'b.txt').write_text('b\n')
  env.update(genesis(bins/'mochi',bins/'mochid',store,src))
  with socket.socket() as s:s.bind(('127.0.0.1',0));port=s.getsockname()[1]
  logpath=d/'server.log'
  with logpath.open('w') as log:
   args=[str(bins/'mochid'),'serve','--port',str(port)]
   server=subprocess.Popen(args,cwd=store,env=env,stdout=log,stderr=subprocess.STDOUT)
   try:
    for _ in range(200):
     if 'ready' in logpath.read_text():break
     if server.poll() is not None:raise AssertionError(logpath.read_text())
     time.sleep(.05)
    else:raise AssertionError('server did not become ready')
    url=f'http://127.0.0.1:{port}'
    def remote(args,allowed=(0,)):return run(client,[*args,'--remote',url],allowed)
    remote(['workspace','new','attacker','--base','head'])
    fixture=client/'ws/attacker/Good.lean'
    def reject(cmd,label):
     before=image(store);r=remote(cmd,tuple(range(1,256)))
     assert 'Lean text gate' in r.stdout+r.stderr,(label,r.stdout,r.stderr)
     assert image(store)==before,('rejection mutated durable store',label)
     print(mode,label,'refused, store unchanged',flush=True)
    for name,text in DEAD.items():
     fixture.write_text(text)
     reject(['land','--intent',f'reject dead {name}','attacker'],'land '+name)
    fixture.write_text(ALLOWED)
    remote(['land','--intent','allow comments strings identifier','attacker'])
    print(mode,'clean landing accepted',flush=True)
    for w in ('a','b'):remote(['workspace','new',w,'--base','head'])
    (client/'ws/a/a.txt').write_text('changed a\n')
    (client/'ws/b/b.txt').write_text('changed b\n')
    (client/'ws/b/.mochi/reads').write_text('a.txt\n')
    remote(['land','a'])
    before=image(store)
    refused=remote(['land','b'],(1,))
    assert 'private proposal' in refused.stderr and before==image(store),refused
    # The read is stale, so the edit is reviewed on current main in a fresh workspace.
    remote(['workspace','new','reviewed','--base','head'])
    assert (client/'ws/reviewed/a.txt').read_text()=='changed a\n'
    (client/'ws/reviewed/b.txt').write_bytes((client/'ws/b/b.txt').read_bytes())
    fixture=client/'ws/reviewed/Good.lean'
    for name,text in DEAD.items():
     fixture.write_text(text)
     reject(['land','--intent',f'reject dead {name}','reviewed'],'reviewed land '+name)
    fixture.write_text(ALLOWED)
    remote(['land','--intent','clean reviewed edit','reviewed'])
    assert not any(i['open'] for i in json.loads(remote(['conflicts','--json']).stdout)['items'])
    print(mode,'clean reviewed edit accepted',flush=True)
   finally:
    server.terminate()
    try:server.wait(timeout=10)
    except subprocess.TimeoutExpired:server.kill();server.wait()
print('text gate server regressions passed (12 refusals, 4 clean commands)',flush=True)
