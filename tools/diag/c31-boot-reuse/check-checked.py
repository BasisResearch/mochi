"""Compare full files/replies from the checked-cache correction's paired runs."""
import argparse, json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('prefix',type=Path)
p.add_argument('--merged',action='store_true',help='also compare post-refresh replay with the original canonical baseline')
a=p.parse_args()
def same_file(a,b):
 with a.open('rb') as x,b.open('rb') as y:
  while True:
   xx=x.read(1048576); yy=y.read(1048576)
   if xx!=yy:return False
   if not xx:return True
summary={'mismatches':0,'groups':{}}
for group in ['prefix32','cove']:
 dirs={k:Path(str(a.prefix)+'-'+group+'-'+k) for k in ['A','B']}
 rs={k:json.loads((d/'result.json').read_text()) for k,d in dirs.items()}
 for r in rs.values():
  assert r['ok'] and r['store_unchanged']
  assert r['mode']=='mapped'
  assert r['store_sha256']==r['after_sha256']
 assert rs['A']['store_sha256']==rs['B']['store_sha256']
 assert rs['A']['queries']==rs['B']['queries']
 assert rs['A']['in_process']==rs['B']['in_process']
 for table in ['index','text-index']:
  assert same_file(dirs['A']/'store/.mochi/footprint'/table,dirs['B']/'store/.mochi/footprint'/table),(group,table)
 for query in rs['A']['queries']:
  assert same_file(dirs['A']/(query+'.response'),dirs['B']/(query+'.response')),(group,query)
 log=(dirs['B']/'daemon.log').read_text()
 assert log.count('exact canonical validation passed')==2,(group,'validation not exercised')
 summary['groups'][group]=rs
if a.merged:
 summary['merged']={}
 for group in ['prefix32','cove']:
  d=Path(str(a.prefix)+'-merged-'+group)
  ref=Path(str(a.prefix)+'-'+group+'-A')
  r=json.loads((d/'result.json').read_text())
  expected=summary['groups'][group]['A']
  assert r['ok'] and r['store_unchanged'] and r['store_sha256']==expected['store_sha256']
  assert r['queries']==expected['queries'] and r['in_process']==expected['in_process']
  for table in ['index','text-index']:
   assert same_file(d/'store/.mochi/footprint'/table,ref/'store/.mochi/footprint'/table),(group,table,'merged')
  for query in expected['queries']:
   assert same_file(d/(query+'.response'),ref/(query+'.response')),(group,query,'merged')
  assert (d/'daemon.log').read_text().count('exact canonical validation passed')==2
  summary['merged'][group]=r
print(json.dumps(summary,indent=2))
