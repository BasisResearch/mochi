"""Link the conflicts differential diagnostic against the workspace's native daemon inputs."""
import os
from pathlib import Path
import re
import subprocess
import sys

spec = Path(__file__).resolve().parents[3] / 'spec'
out, source = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=True, parents=True)
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}

def run(*args):
    subprocess.run(['nice', 'lake', 'env', *map(str, args)], cwd=spec, env=env, check=True)

run('lean', '--root=..', '-c', out/'probe.c', source)
run('leanc', '-O3', '-c', out/'probe.c', '-o', out/'probe.o')
rsp = (spec/'.lake/build/bin/mochid.rsp').read_text()
modules = ['Mochi/Foot/PrefixClean', 'Mochi/Foot/KeyTrace', 'Mochi/Foot/ColdBad', 'Mochi/Foot/ColdRows', 'Mochi/Foot/ConflictsStream', 'Mochi/Foot/BoundedReadPlan', 'Mochi/Foot/ConflictsMeta', 'Mochi/Foot/ConflictsCold', 'Mochi/Foot/ConflictsBound']
for number, module in enumerate(modules):
    if module+'.c.o.export' not in rsp:
        obj = out/f'module-{number}.o'
        run('leanc', '-O3', '-c', spec/'.lake/build/ir'/f'{module}.c', '-o', obj)
        rsp = '"'+str(obj)+'"\n'+rsp
rsp, count = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export', str(out/'probe.o'), rsp)
assert count == 1
(out/'probe.rsp').write_text(rsp)
run('leanc', '-o', out/'probe', '@'+str(out/'probe.rsp'))
print(out/'probe')
