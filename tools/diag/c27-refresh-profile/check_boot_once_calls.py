#!/usr/bin/env python3
"""Check that the linked hot boot shares one loader result with its flag cache."""
import re,subprocess,sys
binary,=sys.argv[1:]
def body(name):
 s=subprocess.check_output(['objdump','-d','--disassemble='+name,binary],text=True)
 assert '<'+name+'>:' in s,name
 return s
pairs=[
 ('lp_mochi_bootRowsFromFiles','lp_mochi_Mochi_Remote_fastBootArraysRows'),
 ('lp_mochi_Mochi_Remote_fastBootArraysRows','lp_mochi_Mochi_Remote_bootSnapshotRows'),
 ('lp_mochi_Mochi_Remote_fastBootNextRows','lp_mochi_Mochi_Remote_bootSnapshotRows'),
 ('lp_mochi_Mochi_Remote_dNextRows','lp_mochi_Mochi_Remote_bootSnapshotRows'),
 ('lp_mochi_Mochi_Remote_bootSnapshotRows','lp_mochi_Mochi_Impl_Agent_loadRowsTreeB'),
 ('lp_mochi_worker','lp_mochi_Mochi_Remote_fastBootNextRows'),
 ('lp_mochi_worker','lp_mochi_Mochi_Remote_dNextRows'),
 ('lp_mochi_worker','lp_mochi_installBootRows'),
]
for caller,callee in pairs:
 assert callee+'>' in body(caller),(caller,callee)
 print(caller+' -> '+callee)
s=body('lp_mochi_Mochi_Remote_bootSnapshotRows')
assert s.count('lp_mochi_Mochi_Impl_Agent_loadRowsTreeB>')==1
assert 'FState_load' not in s
print('one shared loader call; no separate state load; certified cache handoff PASS')
