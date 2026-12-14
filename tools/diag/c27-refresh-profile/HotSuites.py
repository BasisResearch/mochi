#!/usr/bin/env python3
"""Run the four existing integration bodies with only serve forced to --hot.
Original repository scripts and binaries are never modified. Their normal pass
is a separate gate. Output records the source hashes and each hot result.
"""
import argparse,hashlib,json,os,pathlib,shlex,shutil,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('workspace',type=pathlib.Path);p.add_argument('out',type=pathlib.Path);a=p.parse_args()
w=a.workspace.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
with tempfile.TemporaryDirectory(prefix='hot-suites-',dir=out) as tmp:
 t=pathlib.Path(tmp);b=t/'bin';b.mkdir()
 (b/'mochi').symlink_to(w/'spec/.lake/build/bin/mochi')
 real=shlex.quote(str(w/'spec/.lake/build/bin/mochid'))
 wrapper=b/'mochid';wrapper.write_text('#!/bin/sh\nif [ "${1-}" = serve ]; then\n exec '+real+' "$@" --hot\nelse\n exec '+real+' "$@"\nfi\n');wrapper.chmod(0o755)
 results=[]
 for name,path in [('remote','tools/remote_test.sh'),('retry','tools/remote/retry_test.sh'),('limits','tools/remote/limits_test.sh'),('crash','tools/remote/daemon_crash_test.sh')]:
  original=(w/path).read_bytes();lines=original.decode().splitlines(True)
  found=[i for i,s in enumerate(lines) if s.startswith('R=') and '; B=' in s and '; M=' in s];assert len(found)==1,path
  lines[found[0]]='R='+shlex.quote(str(w))+'; B='+shlex.quote(str(b))+'; M=$B/mochi\n'
  script=t/(name+'.sh');script.write_text(''.join(lines))
  env=dict(os.environ,DAEMON='1',LEAN_NUM_THREADS='6')
  with (out/(name+'.log')).open('w') as log:
   result=subprocess.run(['nice','sh',str(script)],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT)
  results.append(dict(name=name,source_sha256=hashlib.sha256(original).hexdigest(),exit=result.returncode))
  (out/'results.json').write_text(json.dumps(results,indent=1)+'\n')
  print(name,('PASS' if result.returncode==0 else 'FAIL'),flush=True)
  if result.returncode:raise SystemExit(result.returncode)
