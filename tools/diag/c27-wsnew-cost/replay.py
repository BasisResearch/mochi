#!/usr/bin/env python3
"""Replay one encoded workspace-new RPC on a new private production-copy store.

The shared land replay's `ok` means 'landing with an id'. Workspace-new has no
change id in its receipt. This wrapper checks its actual workspace success and,
when requested, every reply/object/log byte against the reference. No box access.
"""
import argparse,filecmp,json,pathlib,subprocess,sys
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('binary',type=pathlib.Path);p.add_argument('seed',type=pathlib.Path)
p.add_argument('request',type=pathlib.Path);p.add_argument('out',type=pathlib.Path)
p.add_argument('--reference',type=pathlib.Path);p.add_argument('--nice',type=int,default=10,choices=range(20))
a=p.parse_args();out=a.out.resolve();out.parent.mkdir(parents=True,exist_ok=True)
if out.exists():p.error('output must be a new directory')
shared=pathlib.Path(__file__).resolve().parents[1]/'c27-land-whole-rank/replay-timestamps.py'
with pathlib.Path(str(out)+'.run.log').open('w')as log:
 code=subprocess.run([sys.executable,str(shared),str(a.binary.resolve()),str(a.seed.resolve()),str(a.request.resolve()),str(out),'--nice',str(a.nice),'--sched','--no-private-sample'],stdout=log,stderr=subprocess.STDOUT).returncode
if code:raise SystemExit(code)
r=json.loads((out/'result.json').read_text());receipt=r['requests']['0'];matches={}
if a.reference:
 for name in ['reply-0.bin','.mochi/objects','.mochi/log']:
  matches[name]=filecmp.cmp(a.reference.resolve()/name,out/name,shallow=False)
parent=min(r['processes'].values(),key=lambda x:x['start_ticks'])
result=dict(ok=receipt['http']==200 and receipt['receipt'].get('ok')is True and receipt['receipt'].get('exit')==0 and all(matches.values()),
            seconds=receipt['seconds'],receipt=receipt['receipt'],literal_reference_matches=matches,
            parent_peak_kib=parent['rss_kib'],binary_sha256=r['binary_sha256'],
            private_rss_sampled=r['private_rss_sampled'],generic_land_ok=r['ok'],note='land-specific ok=false is expected for a workspace receipt without a landing id')
(out/'workspace-check.json').write_text(json.dumps(result,indent=1)+'\n')
print(json.dumps(result),flush=True)
if not result['ok']:raise SystemExit(1)
