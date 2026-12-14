#!/usr/bin/env python3
"""Require the linked current declaration reader to use the proved file cache."""
import re,subprocess,sys
prefix='lp_mochi_Mochi_Impl_Agent_'
body=subprocess.run(['objdump','-d','--disassemble='+prefix+'DeclSkipVerts_reads',sys.argv[1]],check=True,capture_output=True,text=True).stdout
edges=re.findall(r'\b(?:call|jmp)\s+[^<\n]*<([^>]+)>',body)
if not any('DeclLinesCached_reads' in x for x in edges) or any(x==prefix+'declReadsIndexed' for x in edges):
 raise SystemExit('FAIL: linked current declaration reader misses the proved lazy line cache')
print('PASS: linked current declaration reader calls DeclLinesCached.reads')
