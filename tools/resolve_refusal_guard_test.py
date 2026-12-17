#!/usr/bin/env python3
"""Compiled refusal regression, on valid private histories emitted by the Lean fixture.
No production requests. Verify byte-exact store/event and workspace preservation
through loaded/mapped local clients and daemon child/in-process commit lanes.
"""
from pathlib import Path
import hashlib, json, os, shutil, socket, subprocess, sys, tempfile, time, urllib.request
r = Path(__file__).resolve().parent.parent
m = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else r/'spec/.lake/build/bin/mochi'
d = Path(sys.argv[2]).resolve() if len(sys.argv)>2 else r/'spec/.lake/build/bin/mochid'
env = {k:v for k,v in os.environ.items() if k not in ('MOCHI_REMOTE','MOCHI_TOKEN','MOCHI_AUTO_UPGRADE','MOCHI_UPGRADED','MOCHI_MAPPED','MOCHI_FOOTPRINT','MOCHID_FOOTPRINT')}
env.update(MOCHI_TOKEN='fixture', MOCHI_DISK_FLOOR='0', MOCHI_RESOLVE_RETRY='1', LEAN_NUM_THREADS='6')
def stamp(root):
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in root.rglob('*') if p.is_file()}
def run(args, cwd):
    return subprocess.run([str(x) for x in args], cwd=cwd, env=env, capture_output=True, text=True, timeout=90)
with tempfile.TemporaryDirectory(prefix='mochi-resolve-refusal-') as tmp:
    t = Path(tmp); env['MOCHI_CACHE'] = str(t/'cache')
    seed = t/'seed'
    p = run(['lake','env','lean','--run',r/'tools/resolve_refusal_guard_test.lean',seed],r/'spec')
    assert p.returncode==0, p.stdout+p.stderr
    print(p.stdout, end='', flush=True)
    token=t/'token'; token.write_text('fixture\n')
    for mode in ('--no-mapped','--mapped'):
      for lane in ('local','child','in-process'):
        for fmt in ('json','text'):
          name = mode[2:]+'-'+lane+'-'+fmt
          store=t/name; shutil.copytree(seed,store)
          client=store
          proc=None
          args=[m,'resolve','L3','--workspace','worker',mode]
          if fmt=='json': args+=['--json']
          try:
            if lane!='local':
              client=t/(name+'-client'); client.mkdir()
              shutil.copytree(seed/'ws',client/'ws')
              with socket.socket() as sock:
                sock.bind(('127.0.0.1',0)); port=sock.getsockname()[1]
              url='http://127.0.0.1:'+str(port)
              log=(t/(name+'.log')).open('w')
              flags=['--plan-in-process'] if lane=='in-process' else []
              proc=subprocess.Popen([str(d),'serve',mode,'--hot','--port',str(port),'--token-file',str(token)]+flags,
                                    cwd=store,env=env,stdout=log,stderr=subprocess.STDOUT)
              for _ in range(300):
                assert proc.poll() is None, (t/(name+'.log')).read_text()
                try:
                  urllib.request.urlopen(url+'/api',timeout=.5).close(); break
                except urllib.error.HTTPError: break
                except (OSError,TimeoutError): time.sleep(.05)
              else: raise AssertionError('daemon not ready '+name)
              args+=['--remote',url]
            # Exclude derived tables/locks. Actual durable frames/events and all
            # workspace files must be byte-exact, even with nonempty reads.
            before_store={x:(store/x).read_bytes() for x in ('.mochi/objects','.mochi/log','.mochi/events.jsonl')}
            before_ws=stamp(client/'ws/worker')
            p=run(args,client)
            assert p.returncode==5, (name,p.returncode,p.stdout,p.stderr)
            if fmt=='json':
              v=json.loads(p.stdout); assert v['committed'] is False and v['exit']==5, v
            assert before_store=={x:(store/x).read_bytes() for x in before_store}, name+' store/event mutation'
            assert before_ws==stamp(client/'ws/worker'), name+' workspace mutation'
            print('PASS compiled resolve refusal: '+name,flush=True)
          finally:
            if proc is not None:
              proc.terminate()
              try:proc.wait(timeout=10)
              except subprocess.TimeoutExpired: proc.kill(); proc.wait(timeout=10)
              log.close()
print('compiled resolve refusal: 12 routes passed, mismatches 0')
