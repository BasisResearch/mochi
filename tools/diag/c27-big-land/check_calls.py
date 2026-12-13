#!/usr/bin/env python3
"""Read-only Linux ELF regression check for the missed tree compilation substitution."""
import re
import subprocess
import sys

if len(sys.argv) != 2:
    raise SystemExit('usage: check_calls.py MOCHID_ELF')
symbol='lp_mochi_Mochi_Forge_Repo_files'
p=subprocess.run(['objdump','-d','--disassemble='+symbol,sys.argv[1]],
                 check=True,capture_output=True,text=True)
calls=re.findall(r'\bcall\s+[^<\n]*<([^>]+)>',p.stdout)
required=['lp_mochi_Mochi_Impl_TreeK_flattenF',
          'lp_mochi_Mochi_Impl_Fast_liveFilesIndexed']
missing=[s for s in required if s not in calls]
old='lp_mochi_Mochi_Impl_TreeK_flatten'
if missing or old in calls:
    print('FAIL: Repo.files does not use the indexed tree path:',missing,
          'reference_flatten_present='+str(old in calls))
    raise SystemExit(1)
print('PASS: Repo.files calls flattenF and liveFilesIndexed; reference flatten absent')
