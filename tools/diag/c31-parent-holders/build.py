"""Build the isolated flat-prefix stamp allocation comparison."""
import os
from pathlib import Path
import re
import subprocess
import sys

spec = Path(__file__).resolve().parents[3] / 'spec'
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True, parents=True)
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}

def run(*args):
    subprocess.run(['nice', 'lake', 'env', *map(str, args)], cwd=spec, env=env, check=True)

source = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else Path(__file__).with_name('StampCheck.lean')
run('lean', '--root=..', '-c', out/'probe.c', source)
run('leanc', '-O3', '-c', out/'probe.c', '-o', out/'probe.o')
run('leanc', '-O3', '-c', spec/'.lake/build/ir/Mochi/Shell/FlatPublishStamp.c', '-o', out/'stamp.o')
run('leanc', '-O3', '-c', spec/'.lake/build/ir/Mochi/Foot/BasisSaved.c', '-o', out/'basis.o')
rsp = (spec/'.lake/build/bin/mochid.rsp').read_text()
rsp, count = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export', str(out/'probe.o'), rsp)
assert count == 1
rsp = '"'+str(out/'stamp.o')+'"\n"'+str(out/'basis.o')+'"\n'+rsp
(out/'probe.rsp').write_text(rsp)
run('leanc', '-o', out/'probe', '@'+str(out/'probe.rsp'))
print(out/'probe')
