"""Build the read-only text-prefetch probe against the current native libraries.
Run from this workspace: python3 tools/diag/c27-refresh-texts/build.py OUT
The probe contains a literal, proved-equal old producer for a fixed-work A/B.
"""
from pathlib import Path
import os,re,subprocess,sys
spec=Path(__file__).resolve().parents[3]/'spec'
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
env={**os.environ,'LEAN_NUM_THREADS':'6'}
def run(*args):
    subprocess.run(['nice','lake','env',*map(str,args)],cwd=spec,env=env,check=True)
subprocess.run(['nice','lake','build','mochi','mochid'],cwd=spec,env=env,check=True)
(out/'Profile.lean').write_text(Path(__file__).with_name('Profile.lean').read_text())
run('lean','--root='+str(out),'-c',out/'profile.c',out/'Profile.lean')
run('leanc','-O3','-c',out/'profile.c','-o',out/'profile.o')
rsp,n=re.subn(r'[^\s\"]*/\.lake/build/ir/Mochid\.c\.o\.export',str(out/'profile.o'),
             (spec/'.lake/build/bin/mochid.rsp').read_text())
assert n==1
(out/'profile.rsp').write_text(rsp)
run('leanc','-o',out/'profile','@'+str(out/'profile.rsp'))
print(out/'profile',flush=True)
