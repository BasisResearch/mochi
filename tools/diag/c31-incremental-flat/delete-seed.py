"""Build a deletion-heavy encoded seed for actual daemon A/B measurements."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

repo = Path(__file__).resolve().parents[3]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('output', type=Path)
p.add_argument('--lines', type=int, default=20000)
p.add_argument('--deletes', type=int, default=1000)
a = p.parse_args()
if a.output.exists() or not 0 < a.deletes < a.lines:
    p.error('output must be new, with 0 < deletes < lines')
spec = repo / 'spec'
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}
with tempfile.TemporaryDirectory(prefix='mochi-delete-seed-') as tmp:
    out = Path(tmp)
    def run(*cmd):
        subprocess.run(['nice', 'lake', 'env', *map(str, cmd)],
                       cwd=spec, env=env, check=True)
    run('lean', '--root=..', '-c', out / 'seed.c',
        Path(__file__).with_name('DeleteSeed.lean'))
    run('leanc', '-O3', '-c', out / 'seed.c', '-o', out / 'seed.o')
    rsp = (spec / '.lake/build/bin/mochid.rsp').read_text()
    rsp, n = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export',
                     str(out / 'seed.o'), rsp)
    assert n == 1, 'expected one daemon root object'
    (out / 'seed.rsp').write_text(rsp)
    run('leanc', '-o', out / 'seed', '@' + str(out / 'seed.rsp'))
    subprocess.run([str(out / 'seed'), str(a.output.resolve()),
                    str(a.lines), str(a.deletes)], env=env, check=True)
