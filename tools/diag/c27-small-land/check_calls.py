#!/usr/bin/env python3
"""Check the linked loaded landing reaches its proved hot implementations."""
import subprocess
import sys

binary, = sys.argv[1:]

def body(symbol):
    text = subprocess.check_output(
        ['objdump', '-d', '--disassemble=' + symbol, binary], text=True)
    assert '<' + symbol + '>:' in text, symbol
    return text

for caller, callee in [
    ('lp_mochi_Mochi_Remote_ReplanPrepared_runLand',
     'lp_mochi_Mochi_Impl_Agent_buildReadsBA'),
    ('lp_mochi_Mochi_Impl_Agent_buildReadsBA',
     'lp_mochi_Mochi_Impl_Agent_BuiltRootsStream_cache'),
    ('lp_mochi_Mochi_Impl_Agent_buildReadsBA',
     'lp_mochi_Mochi_Impl_Agent_BuiltRootsStream_rootsA'),
    ('lp_mochi_Mochi_Remote_TreeScene_baseCompute',
     'lp_mochi_Mochi_Impl_Agent_BaseScanIndexed_tree'),
]:
    assert callee + '>' in body(caller), (caller, callee)
    print(caller + ' -> ' + callee)
print('linked byte-array build-read and indexed base-tree paths PASS')
