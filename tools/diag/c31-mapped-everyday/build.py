"""Build the native old/new mapped-write reader comparison."""
import os
from pathlib import Path
import re
import subprocess
import sys

spec = Path(__file__).resolve().parents[3] / 'spec'
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=False, parents=True)
env = {**os.environ, 'LEAN_NUM_THREADS': '6'}


def run(*args):
    subprocess.run(['nice', 'lake', 'env', *map(str, args)], cwd=spec, env=env, check=True)


source = Path(__file__).with_name('Check.lean')
run('lean', '--root=..', '-c', out / 'check.c', source)
run('leanc', '-O3', '-c', out / 'check.c', '-o', out / 'check.o')
rsp = (spec / '.lake/build/bin/mochid.rsp').read_text()
rsp, count = re.subn(r'[^\s"]*/\.lake/build/ir/Mochid\.c\.o\.export', str(out / 'check.o'), rsp)
assert count == 1
for module in ['WsNewLocal', 'CheckoutNumbered', 'ConflictsMeta', 'ConflictsCold', 'ConflictsBound', 'ConflictsMemo', 'IdLookup', 'ResolveStreamItems', 'ResolveEveryday', 'CheckoutMerge', 'ResolvePrepared', 'CheckoutMergeTab', 'EverydayPlan', 'ConflictReadPaths', 'ConflictsPaths', 'ResolveIndexed', 'EverydayIndexed', 'DeclEmpty', 'DropMeta', 'ConflictsDrops', 'StrictRetryTab', 'PrepareResolve', 'FlagReadsSparse', 'PlainCheckout', 'DeclTouched', 'DeclNativeSkip', 'PreparedAdvance', 'ResolveTabReply', 'PrefixMemo', 'SnapshotJoinMemo', 'ResolveKnown', 'ResolveStaleItems', 'SnapshotPrefix', 'ConflictLazyReads', 'ResolveKnownFiles', 'TreeJoinMemo', 'SnapshotRootMemo', 'PrefixQuery', 'TreePastGroups', 'TreeQueryFast', 'TreeHeadMemo', 'SnapshotDense', 'BasisTree', 'CheckoutTree', 'EverydayBasis']:
    obj = out / (module + '.o')
    run('leanc', '-O3', '-c', spec / '.lake/build/ir/Mochi/Foot' / (module + '.c'), '-o', obj)
    # The daemon may already import this module after integration. Replace its
    # object instead of linking the same symbols twice; pre-integration builds
    # still need the extra object prepended.
    pattern = r'[^\s"]*/\.lake/build/ir/Mochi/Foot/' + re.escape(module) + r'\.c\.o\.export'
    rsp, count = re.subn(pattern, str(obj), rsp)
    assert count <= 1, (module, count)
    if count == 0:
        rsp = '"' + str(obj) + '"\n' + rsp
(out / 'check.rsp').write_text(rsp)
run('leanc', '-o', out / 'check', '@' + str(out / 'check.rsp'))
print(out / 'check')
