#!/usr/bin/env python3
"""Verify the linked current reader reaches the proved compact marker implementation."""
import re, subprocess, sys
prefix = "lp_mochi_Mochi_Impl_Agent_"
body = subprocess.run(["objdump", "-d", "--disassemble="+prefix+"DeclSkipVerts_reads", sys.argv[1]], check=True, capture_output=True, text=True).stdout
edges = re.findall(r"\b(?:call|jmp)\s+[^<\n]*<([^>]+)>", body)
if not any(x == prefix+"DeclMarks_reads" for x in edges):
    raise SystemExit("FAIL: current linked declaration reader misses DeclMarks.reads")
if any(x in [prefix+"declReadsIndexed", prefix+"DeclLinesCached_reads"] for x in edges):
    raise SystemExit("FAIL: current linked declaration reader bypasses compact markers")
print("PASS: current linked declaration reader calls DeclMarks.reads")
