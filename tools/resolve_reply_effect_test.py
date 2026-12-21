#!/usr/bin/env python3
"""Compiled reply-effect regression, on valid private histories emitted by the Lean fixture.
No production requests. Compare actual store/workspace writes with fields for
fresh commits and lost-acknowledgement replays on loaded/mapped local and daemon lanes.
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
with tempfile.TemporaryDirectory(prefix='mochi-resolve-reply-effect-') as tmp:
    t = Path(tmp); env['MOCHI_CACHE'] = str(t/'cache')
    seed = t/'seed'
    p = run(['lake','env','lean','--run',r/'tools/resolve_reply_effect_test.lean',seed],r/'spec')
    assert p.returncode==0, p.stdout+p.stderr
    print(p.stdout, end='', flush=True)
    token=t/'token'; token.write_text('fixture\n')
    for mode in ('--no-mapped','--mapped'):
      for lane in ('local','child','in-process'):
        for scenario in ('fresh','replay'):
          name = mode[2:]+'-'+lane+'-'+scenario
          store=t/name; shutil.copytree(seed/scenario,store)
          client=store
          proc=None
          args=[m,'resolve','L3','--workspace','worker','--read','b','--json',mode]
          try:
            if lane!='local':
              client=t/(name+'-client'); client.mkdir()
              shutil.copytree(seed/scenario/'ws',client/'ws')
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
            # Compare durable append prefixes and every workspace file with
            # this attempt's claims; derived tables/locks are excluded.
            before_store={x:(store/x).read_bytes() for x in ('.mochi/objects','.mochi/log','.mochi/events.jsonl')}
            before_ws=stamp(client/'ws/worker')
            p=run(args,client)
            assert p.returncode==(0 if scenario=='fresh' else 5), (name,p.returncode,p.stdout,p.stderr)
            v=json.loads(p.stdout)
            assert v['exit']==p.returncode and v['resolved']==['L3'] and v['open']==[], v
            assert v['committed'] is (scenario=='fresh'), v
            assert v['change']==(5 if scenario=='fresh' else None), v
            assert v['replayed_change']==(None if scenario=='fresh' else 5), v
            expected=['.mochi/base','.mochi/modes','.mochi/reads'] if scenario=='fresh' else []
            assert sorted(v['wrote'])==['ws/worker/'+x for x in expected] and v['removed']==[], v
            if scenario=='replay':
                # No original workspace event in the synthetic store. A lost ack
                # identifies the old change but cannot prove preserved intent.
                assert v['status']=='already_resolved' and v['resolved_by']==5 and not v['ok'],v
                assert any(r['status']=='uncertain' for r in v['reconciliation']),v
                assert before_ws==stamp(client/'ws/worker'), name
            after_ws=stamp(client/'ws/worker')
            changed=[x for x in after_ws if before_ws.get(x)!=after_ws[x]]
            assert sorted(changed)==expected,(name,changed)
            after_store={x:(store/x).read_bytes() for x in before_store}
            for path in ('.mochi/objects','.mochi/log'):
              assert after_store[path].startswith(before_store[path]), name+' store prefix'
              assert (after_store[path]!=before_store[path])==(scenario=='fresh'), name+' append claim'
            assert after_store['.mochi/events.jsonl'].startswith(before_store['.mochi/events.jsonl']), name+' event prefix'
            events=after_store['.mochi/events.jsonl'][len(before_store['.mochi/events.jsonl']):]
            if scenario=='fresh':assert events, name+' missing acknowledgement event'
            else:assert not events, name+' replay appended an event'
            print('PASS compiled resolve reply-effect: '+name,flush=True)
          finally:
            if proc is not None:
              proc.terminate()
              try:proc.wait(timeout=10)
              except subprocess.TimeoutExpired: proc.kill(); proc.wait(timeout=10)
              log.close()
print('compiled resolve reply-effect: 12 routes passed, mismatches 0')
