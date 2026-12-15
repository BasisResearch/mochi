"""Build the checked-delta flat-table differential driver against the workspace's native library."""
import os
from pathlib import Path
import re
import subprocess
import sys

repo = Path(__file__).resolve().parents[3]
spec = repo / 'spec'
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}

def run(*cmd):
    subprocess.run(['nice', 'lake', 'env', *map(str, cmd)], cwd=spec, env=env, check=True)

source = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else Path(__file__).with_name('Check.lean')
run('lean', '--root=..', '-c', out/'check.c', source)
run('leanc', '-O3', '-c', out/'check.c', '-o', out/'check.o')
rsp = (spec/'.lake/build/bin/mochid.rsp').read_text()
modules = ['Mochi/Foot/FlatIncremental','Mochi/Impl/Fast/DocLinks',
           'Mochi/Impl/Fast/DocCertificate','Mochi/Impl/Fast/DocDelta',
           'Mochi/Foot/FlatDelta','Mochi/Foot/FlatSavedDelta','Mochi/Impl/Fast/Proof/CompactStore']
objects = []
for i, mod in enumerate(modules):
    if f'{mod}.c.o.export' in rsp:
        continue
    obj = out/f'module-{i}.o'
    run('leanc','-O3','-c',spec/'.lake/build/ir'/f'{mod}.c','-o',obj)
    objects.append(obj)
rsp = (spec/'.lake/build/bin/mochid.rsp').read_text()
rsp, count = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export',
    str(out/'check.o'), rsp)
assert count == 1
for obj in objects:
    rsp = '"'+str(obj)+'"\n'+rsp
if 'Mochi/Shell/FootRead.c.o.export' not in rsp:
    rsp = '"'+str(spec/'.lake/build/ir/Mochi/Shell/FootRead.c.o.export')+'"\n'+rsp
(out/'check.rsp').write_text(rsp)
run('leanc', '-o', out/'check', '@'+str(out/'check.rsp'))
print(out/'check')
