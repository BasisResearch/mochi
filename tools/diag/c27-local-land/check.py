#!/usr/bin/env python3
"""Compare cold reference and prepared local land on private small Twin stores.
No daemon, network request, production store, or external project is used.
"""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,tempfile

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('reference',type=Path);ap.add_argument('candidate',type=Path);ap.add_argument('out',type=Path)
 a=ap.parse_args();a.reference=a.reference.resolve();a.candidate=a.candidate.resolve();a.out=a.out.resolve();a.out.mkdir()
 env=dict(os.environ,LEAN_NUM_THREADS='6',MOCHI_AUTO_UPGRADE='0',MOCHI_CAS='0',PYTHONDONTWRITEBYTECODE='1')
 for k in ['MOCHI_REMOTE','MOCHI_TOKEN','MOCHI_HOT','MOCHI_MAPPED','MOCHI_READS_LOG']:env.pop(k,None)
 def cli(bin,cwd,args,hot=None):
  e=env.copy()
  if hot is not None:e['MOCHI_HOT']=hot
  q=subprocess.run([str(bin),*args],cwd=cwd,env=e,capture_output=True,timeout=120)
  return q
 def setup(cwd,args):
  q=cli(a.reference,cwd,args,'0')
  assert q.returncode in [0,3,5],(args,q.returncode,q.stdout,q.stderr)
  return q
 with tempfile.TemporaryDirectory(prefix='mochi-local-land-check-') as td:
  t=Path(td);src=t/'src';src.mkdir();(src/'f.txt').write_text('base\nline2\n');(src/'A.lean').write_text('namespace LocalLandCheck\ndef a : Nat := 1\ntheorem a_eq : a = 1 := by rfl\nend LocalLandCheck\n');(src/'blob').write_bytes(bytes([0,255,10,13,0]))
  seed=t/'seed';seed.mkdir();setup(seed,['init']);setup(seed,['snapshot','--agent','setup',str(src)]);setup(seed,['workspace','new','work','--base','1'])
  results=[]
  cases=['text','lean','binary','add-remove','bad-base','missing-base','stale','dirty-untouched','unknown-origin','forced-history','forced-native','retry']
  for case in cases:
   base=t/('base-'+case);shutil.copytree(seed,base)
   if case=='stale':
    setup(base,['workspace','new','other','--base','1']);(base/'ws/other/f.txt').write_text('other\nline2\n');setup(base,['land','other','--json']);(base/'ws/work/.mochi/reads').write_text('f.txt\n');(base/'ws/work/A.lean').write_text((src/'A.lean').read_text()+'\n-- work\n')
   elif case=='dirty-untouched':
    for name in ['x','y']:setup(base,['workspace','new',name,'--base','1'])
    (base/'ws/x/f.txt').write_text('x\n');setup(base,['land','x','--json']);(base/'ws/y/f.txt').write_text('y\n');setup(base,['land','y','--json']);setup(base,['workspace','new','dirty','--base','head'])
    shutil.rmtree(base/'ws/work');(base/'ws/dirty').rename(base/'ws/work');(base/'ws/work/A.lean').write_text((src/'A.lean').read_text()+'\n-- harmless\n')
   elif case in ['text','unknown-origin','forced-history','forced-native','retry']:(base/'ws/work/f.txt').write_text('changed\nline2\n')
   elif case=='lean':(base/'ws/work/A.lean').write_text((src/'A.lean').read_text().replace(':= 1',':= 2').replace('a = 1','a = 2'))
   elif case=='binary':(base/'ws/work/blob').write_bytes(bytes([0,254,10,13,0]))
   elif case=='add-remove':(base/'ws/work/f.txt').unlink();(base/'ws/work/new.txt').write_text('new\n')
   elif case=='bad-base':(base/'ws/work/.mochi/base').write_text('invalid!\n')
   elif case=='missing-base':(base/'ws/work/.mochi/base').write_text('99999\n')
   for p in [base/'.mochi/footprint']:
    if p.exists():shutil.rmtree(p)
   (base/'.mochi/remote').write_text('https://example.invalid/unverified\n' if case=='unknown-origin' else 'https://mochi.kirancodes.me\n')
   arms=[]
   for name,bin,hot in [('reference',a.reference,'0'),('candidate',a.candidate,None)]:
    d=t/(case+'-'+name);shutil.copytree(base,d)
    if name=='candidate' and case in ['forced-history','forced-native']:hot='0' if case=='forced-history' else '1'
    argv=['land','--mapped','--agent','check','--intent','same intent','work','--json']
    before=(d/'ws/work/.mochi/base').read_bytes()
    q=cli(bin,d,argv,hot)
    if case=='retry':
     canonical={n:(d/'.mochi'/n).read_bytes() for n in ['objects','log']}
     (d/'ws/work/.mochi/base').write_bytes(before)
     retried=cli(bin,d,argv,hot)
     assert retried.returncode==q.returncode and retried.stdout==q.stdout and retried.stderr==q.stderr
     assert all((d/'.mochi'/n).read_bytes()==v for n,v in canonical.items()),'retry appended another change'
     q=retried
    (a.out/(case+'-'+name+'.stdout')).write_bytes(q.stdout);(a.out/(case+'-'+name+'.stderr')).write_bytes(q.stderr)
    files={str(p.relative_to(d/'ws/work')):hashlib.sha256(p.read_bytes()).hexdigest() for p in (d/'ws/work').rglob('*') if p.is_file() and p.name!='status-cache'}
    events=[]
    if (d/'.mochi/events.jsonl').exists():
     for line in (d/'.mochi/events.jsonl').read_text().splitlines():
      if not line:continue
      e=json.loads(line);e.pop('ts',None);events.append(e)
    arms.append({'exit':q.returncode,'stdout':q.stdout,'stderr':q.stderr,'files':files,'events':events,'store':{n:(d/'.mochi'/n).read_bytes() for n in ['objects','log']}})
   diffs=[k for k in arms[0] if arms[0][k]!=arms[1][k]]
   results.append({'case':case,'exit':arms[0]['exit'],'mismatches':diffs});print(json.dumps(results[-1]),flush=True)
  mismatches=sum(bool(x['mismatches']) for x in results);report={'cases':results,'mismatches':mismatches};(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print('mismatches',mismatches,flush=True);return int(bool(mismatches))
if __name__=='__main__':raise SystemExit(main())
