"""Compile the differential driver natively using the existing daemon link inputs."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

repo = Path(__file__).resolve().parents[3]
spec = repo / 'spec'
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}
with tempfile.TemporaryDirectory(prefix='mochi-flat-check-') as tmp:
    out = Path(tmp)
    def run(*cmd):
        subprocess.run(['nice', 'lake', 'env', *map(str, cmd)], cwd=spec, env=env, check=True)
    run('lean', '--root=..', '-c', out / 'check.c', Path(__file__).with_name('Check.lean'))
    run('leanc', '-O3', '-c', out / 'check.c', '-o', out / 'check.o')
    rsp = (spec / '.lake/build/bin/mochid.rsp').read_text()
    rsp, count = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export',
                         str(out / 'check.o'), rsp)
    assert count == 1, 'expected one daemon root object'
    (out / 'check.rsp').write_text(rsp)
    run('leanc', '-o', out / 'check', '@' + str(out / 'check.rsp'))
    subprocess.run([str(out / 'check')], env=env, check=True)
