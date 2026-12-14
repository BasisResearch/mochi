#!/usr/bin/env python3
"""Compile the existing child ABI twice; compare bytes and terminal cap statuses.

Local processes only. The bulk case touches a private parent allocation before
fork so smaps_rollup has inherited pages to walk, like a loaded daemon.
"""
import argparse,hashlib,json,os,pathlib,subprocess
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('old',type=pathlib.Path);p.add_argument('new',type=pathlib.Path)
p.add_argument('out',type=pathlib.Path)
a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
w=pathlib.Path(__file__).resolve().parents[3]
toolchain=pathlib.Path(subprocess.check_output(['lean','--print-prefix'],cwd=w/'spec',text=True).strip())
harness=pathlib.Path(__file__).with_name('child_transport_check.c').resolve()
result=dict(harness_sha256=hashlib.sha256(harness.read_bytes()).hexdigest(),toolchain=str(toolchain),runs=[])
cases=[('empty',0,0,0,0,0),('one-byte',0,1,0,0,0),('pipe-boundary',0,8192,0,0,0),
       ('growth-boundary',0,65536,0,0,0),('one-mib',0,1048576,0,0,0),
       ('bulk-with-shared-parent',512*1048576,25271456,0,0,0),
       ('time-cap',0,1,0,200,1),('memory-cap',0,1,16*1048576,300,5),
       ('child-failure',0,0,0,0,2)]
for label,source in [('old',a.old.resolve()),('new',a.new.resolve())]:
 binary=out/label
 command=['cc','-O2','-I'+str(toolchain/'include'),str(harness),str(source),
          '-L'+str(toolchain/'lib/lean'),'-Wl,-rpath,'+str(toolchain/'lib/lean'),'-lleanshared','-o',str(binary)]
 subprocess.run(command,check=True)
 result[label+'_source_sha256']=hashlib.sha256(source.read_bytes()).hexdigest()
 for name,*args in cases:
  timed=out/(label+'-'+name+'.time')
  run=subprocess.run(['/usr/bin/time','-v','-o',str(timed),str(binary),*map(str,args)],capture_output=True,text=True,timeout=90)
  row=dict(arm=label,case=name,args=args,exit=run.returncode,stdout=run.stdout.strip(),stderr=run.stderr.strip())
  result['runs'].append(row);(out/'results.json').write_text(json.dumps(result,indent=1)+'\n')
  print(label,name,run.returncode,run.stdout.strip(),flush=True)
  if run.returncode:raise SystemExit(run.returncode)
result['ok']=True;(out/'results.json').write_text(json.dumps(result,indent=1)+'\n')
