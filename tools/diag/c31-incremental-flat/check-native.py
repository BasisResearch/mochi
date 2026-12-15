"""Compile the differential driver natively using the existing daemon link inputs."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

repo = Path(__file__).resolve().parents[3]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--classes', action='store_true', help='also exercise the graph cache and fallback')
parser.add_argument('--ranks', action='store_true', help='exercise checked candidate/rank reuse')
parser.add_argument('--chains', action='store_true', help='exercise checked positive-chain reuse')
parser.add_argument('--growth', action='store_true', help='exercise delta-only dead-edge growth reuse')
parser.add_argument('--links', action='store_true', help='compare complete checked-document replay with the old growth loader')
args = parser.parse_args()
if sum((args.ranks, args.classes, args.chains, args.growth, args.links)) > 1:
    parser.error('--ranks, --classes, --chains, --growth and --links are mutually exclusive')
spec = repo / 'spec'
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}
with tempfile.TemporaryDirectory(prefix='mochi-flat-check-') as tmp:
    out = Path(tmp)
    def run(*cmd):
        subprocess.run(['nice', 'lake', 'env', *map(str, cmd)], cwd=spec, env=env, check=True)
    driver = ('CheckLinks.lean' if args.links else 'CheckGrowth.lean' if args.growth else
              'CheckChains.lean' if args.chains else
              'CheckRanks.lean' if args.ranks else
              'CheckClasses.lean' if args.classes else 'Check.lean')
    run('lean', '--root=..', '-c', out / 'check.c', Path(__file__).with_name(driver))
    run('leanc', '-O3', '-c', out / 'check.c', '-o', out / 'check.o')
    rsp = (spec / '.lake/build/bin/mochid.rsp').read_text()
    rsp, count = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export',
                         str(out / 'check.o'), rsp)
    assert count == 1, 'expected one daemon root object'
    (out / 'check.rsp').write_text(rsp)
    run('leanc', '-o', out / 'check', '@' + str(out / 'check.rsp'))
    subprocess.run([str(out / 'check')], env=env, check=True)
