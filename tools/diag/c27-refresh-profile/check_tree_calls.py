#!/usr/bin/env python3
"""Check that the compiled refresh reaches the proved indexed tree reports."""
import subprocess
import sys
binary, = sys.argv[1:]
prefix = 'lp_mochi_Mochi_Impl_Agent_'

def body(symbol):
    text = subprocess.check_output(['objdump', '-d', '--disassemble=' + symbol, binary], text=True)
    assert '<' + symbol + '>:' in text, symbol
    return text

for caller, callee in [
    ('undecided', 'lenientTreeG'),
    ('undecided', 'treeConflictsG'),
    ('openRowsWithY', 'treeConflictsG'),
    ('treeConflictPaths', 'treeConflictsG'),
    ('viewFilesAny', 'lenientTreeG'),
]:
    assert prefix + callee + '>' in body(prefix + caller), (caller, callee)
    print(caller + ' -> ' + callee)
for caller in ['treeConflictsG', 'lenientTreeG']:
    assert prefix + 'lenientPlacesG>' in body(prefix + caller), caller
    assert prefix + 'locationGroups>' in body(prefix + caller), caller
    print(caller + ' -> lenientPlacesG, locationGroups')
print('compiled tree-report callers PASS')
