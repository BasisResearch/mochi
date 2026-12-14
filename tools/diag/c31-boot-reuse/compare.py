"""Compare run.py's quiet A/B copies, including complete replies and table bytes."""
import argparse, hashlib, json, statistics
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('prefix',type=Path,help='directory prefix, e.g. /tmp/boot-reuse')
p.add_argument('--single-prod',action='store_true',help='one production-copy before/after pair; Cove still has two each')
p.add_argument('--loaded-control',action='store_true')
a=p.parse_args()
def digest(path):
 with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def same_file(a,b):
 with a.open('rb') as x,b.open('rb') as y:
  while True:
   xx=x.read(1048576);yy=y.read(1048576)
   if xx!=yy:return False
   if not xx:return True
def directory(label):return Path(str(a.prefix)+'-'+label)
def read(label):
 d=directory(label);r=json.loads((d/'result.json').read_text())
 assert r['ok'] and r['store_unchanged'],label
 assert r['store_sha256']==r['after_sha256'],label
 return r
summary={'groups':{},'mismatches':0}
for group in ['cove','prod']:
 keys=['A1','B1'] if a.single_prod and group=='prod' else ['A1','B1','B2','A2']
 rs={k:read(group+'-'+k) for k in keys}
 old_keys=[k for k in keys if k.startswith('A')];new_keys=[k for k in keys if k.startswith('B')]
 assert len({rs[k]['sha256'] for k in old_keys})==len({rs[k]['sha256'] for k in new_keys})==1
 assert all(r['mode']=='mapped' for r in rs.values())
 assert len({r.get('in_process',False) for r in rs.values()})==1
 ref=directory(group+'-A1')
 tables=['index','text-index']
 for k,r in rs.items():
  d=directory(group+'-'+k)
  assert r['store_sha256']==rs['A1']['store_sha256'],(group,k,'store')
  assert r['queries']==rs['A1']['queries'],(group,k,'query hashes')
  for name in r['queries']:
   assert same_file(d/(name+'.response'),ref/(name+'.response')),(group,k,name)
  for name in tables:
   assert same_file(d/'store/.mochi/footprint'/name,ref/'store/.mochi/footprint'/name),(group,k,name)
  if k.startswith('B'):
   log=(d/'daemon.log').read_text()
   assert 'index: kept locator/index' in log and 'text index: kept' in log,(group,k,'cache misses')
 summary['groups'][group]={
  'in_process':rs['A1'].get('in_process',False),
  'old_samples':len(old_keys),'new_samples':len(new_keys),
  'runs':{k:{'boot_ready_s':r['boot_ready_s'],'ready_kib':r['ready_kib'],'sha256':r['sha256'],'phases':r['phases']} for k,r in rs.items()},
  'old_median_s':statistics.median(rs[k]['boot_ready_s'] for k in old_keys),
  'new_median_s':statistics.median(rs[k]['boot_ready_s'] for k in new_keys),
  'old_peak_kib':max(rs[k]['ready_kib']['VmHWM'] for k in old_keys),
  'new_peak_kib':max(rs[k]['ready_kib']['VmHWM'] for k in new_keys),
  'store_sha256':rs['A1']['store_sha256'],'queries':rs['A1']['queries'],
  'canonical_table_sha256':{n:digest(ref/'store/.mochi/footprint'/n) for n in tables}}
if a.loaded_control:
 old=read('prod-loaded-A');new=read('prod-loaded-B')
 assert old['store_sha256']==new['store_sha256'] and old['queries']==new['queries']
 for name in old['queries']:
  assert (directory('prod-loaded-A')/(name+'.response')).read_bytes()==(directory('prod-loaded-B')/(name+'.response')).read_bytes()
 summary['loaded_control']={k:{'boot_ready_s':r['boot_ready_s'],'ready_kib':r['ready_kib'],'sha256':r['sha256']} for k,r in [('old',old),('new',new)]}
else:
 summary['loaded_control']={'measured':False,'scope':'mapped boot only; both loaded and mapped runtime gates passed'}
print(json.dumps(summary,indent=2))
