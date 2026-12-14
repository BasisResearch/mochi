"""Build the flat-table differential driver against the workspace's native library."""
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

run('lean', '--root=..', '-c', out/'check.c', Path(__file__).with_name('Check.lean'))
run('leanc', '-O3', '-c', out/'check.c', '-o', out/'check.o')
source = spec/'.lake/build/ir/Mochi/Foot/FlatIncremental.c'
run('leanc', '-O3', '-c', source, '-o', out/'incremental.o')
rsp = (spec/'.lake/build/bin/mochid.rsp').read_text()
rsp, count = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export',
    str(out/'check.o'), rsp)
assert count == 1
rsp = '"'+str(out/'incremental.o')+'"\n"'+str(
    spec/'.lake/build/ir/Mochi/Shell/FootRead.c.o.export')+'"\n'+rsp
(out/'check.rsp').write_text(rsp)
run('leanc', '-o', out/'check', '@'+str(out/'check.rsp'))
print(out/'check')
