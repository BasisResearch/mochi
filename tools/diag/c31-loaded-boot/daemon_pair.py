"""Compare private daemon copies; invoke under /tmp/mochi-footcheck.lock."""
from pathlib import Path
import argparse,hashlib,json,os,stat,subprocess,sys

p=argparse.ArgumentParser()
p.add_argument('before',type=Path);p.add_argument('after',type=Path)
p.add_argument('client',type=Path);p.add_argument('seed',type=Path)
p.add_argument('output',type=Path)
a=p.parse_args()
out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
probe=Path(__file__).with_name('daemon_probe.py')
for name,binary,warm in [('before-cold',a.before,False),('after-cold',a.after,False),
                         ('before-warm',a.before,True),('after-warm',a.after,True)]:
    args=[sys.executable,str(probe),str(binary.resolve()),str(a.client.resolve()),
          str(a.seed.resolve()),str(out/name)]
    if warm:args+=['--boot-only','--warm-flags',str(out/'before-cold/at-ready.flags')]
    else:args+=['--land']
    with (out/(name+'.log')).open('wb') as log:
        result=subprocess.run(args,stdout=log,stderr=subprocess.STDOUT)
    print(name,result.returncode,flush=True)
    if result.returncode:raise SystemExit(result.returncode)

def files(root):
    result={}
    for dirpath,dirs,names in os.walk(root,followlinks=False):
        if Path(dirpath)==root:dirs[:]=[d for d in dirs if d!='.mochi']
        for name in names+list(dirs):
            path=Path(dirpath)/name;info=path.lstat()
            if stat.S_ISLNK(info.st_mode):value=('link',os.readlink(path))
            elif stat.S_ISREG(info.st_mode):
                with path.open('rb') as f: digest=hashlib.file_digest(f,'sha256').hexdigest()
                value=('file',stat.S_IMODE(info.st_mode),info.st_size,digest)
            else:continue
            result[str(path.relative_to(root))]=value
    return result

before=out/'before-cold';after=out/'after-cold';checks=[]
for name in ['first-refresh.out','post-land-refresh.out','land.out','at-ready.flags',
             'store/.mochi/objects','store/.mochi/log','store/.mochi-flags']:
    checks.append((name,(before/name).read_bytes()==(after/name).read_bytes()))
bf=files(before/'clients/ws/probe');af=files(after/'clients/ws/probe')
for name in sorted(bf.keys()|af.keys()):checks.append(('workspace/'+name,bf.get(name)==af.get(name)))
for name in ['before-warm','after-warm']:
    checks.append((name+'/at-ready.flags',(out/name/'at-ready.flags').read_bytes()==(before/'at-ready.flags').read_bytes()))
runs={name:json.loads((out/name/'result.json').read_text()) for name in
      ['before-cold','after-cold','before-warm','after-warm']}
summary={'checks':len(checks),'mismatches':sum(not ok for _,ok in checks),
         'wrong':[name for name,ok in checks if not ok],'workspace_files':len(bf),
         'source_unchanged':all(r['source_unchanged'] for r in runs.values()),'runs':runs}
(out/'comparison.json').write_text(json.dumps(summary,indent=2)+'\n')
print('checks',summary['checks'],'mismatches',summary['mismatches'],flush=True)
assert summary['mismatches']==0 and summary['source_unchanged']
