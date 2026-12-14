#!/usr/bin/env python3
"""Verify both loaded P4 callers reach the proved byte-array comparison."""
import subprocess
import sys

daemon, profile = sys.argv[1:]


def body(binary, symbol):
    text = subprocess.check_output(
        ['objdump', '-d', '--disassemble=' + symbol, binary], text=True)
    assert '<' + symbol + '>:' in text, symbol
    return text


prefix = 'lp_mochi_'
array = prefix + 'Mochi_Impl_Agent_P4Array_'
prepared = prefix + 'Mochi_Remote_ReplanPrepared_'
loop = prefix + 'List_mapTR_loop___at___00Mochi_Impl_Agent_P4Array_rebase_spec__0'
for caller, callee in [
    (prepared + 'runLandU', prepared + 'landChecked___redArg'),
    (prepared + 'landChecked___redArg', array + 'run'),
    (prefix + 'Mochi_Remote_TreeScene_p4', loop),
    (loop, array + 'step'),
    (array + 'step', array + 'compareLines'),
    (array + 'compareLines', array + 'compareLines___lam__0'),
    (array + 'compareLines___lam__0', prefix + 'Mochi_Impl_Fast_FView_fileLinesA'),
    (array + 'compareLines', array + 'compareLines___lam__1'),
    (array + 'compareLines___lam__1', prefix + 'Mochi_Impl_Fast_FView_fileLinesA'),
    (array + 'sameLines', 'lean_sarray_eq_cold'),
]:
    assert callee + '>' in body(daemon, caller), (caller, callee)
    print(caller + ' -> ' + callee)

for suffix in ('___lam__2', '___lam__3'):
    rendering = body(daemon, array + 'compareLines' + suffix)
    assert 'FView_fileLines' not in rendering, suffix
print('fallback rendering reuses array thunks without flattening again')

# The original comparator is kept under a separate symbol, with no csimp.
reference = prefix + 'Reference_p4Compare'
assert 'P4Array' not in body(profile, reference)
assert prefix + 'Mochi_Impl_Fast_FView_fileLines>' in body(
    profile, reference + '___lam__0')
print('shipping P4 array path and independent original comparator PASS')
