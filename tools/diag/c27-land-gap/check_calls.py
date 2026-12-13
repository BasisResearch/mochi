#!/usr/bin/env python3
"""Check the linked legacy landing reply, not just presence of fast symbols."""
import re
import subprocess
import sys

if len(sys.argv) != 2:
    raise SystemExit('usage: check_calls.py MOCHID_ELF')
prefix = 'lp_mochi_Mochi_Impl_Agent_'
symbol = prefix + 'landReplyOfOVI'
output = subprocess.run(['objdump', '-d', '--disassemble=' + symbol, sys.argv[1]],
                        check=True, capture_output=True, text=True).stdout
calls = re.findall(r'\bcall\s+[^<\n]*<([^>]+)>', output)
required = {prefix + 'ReportEarly_report', prefix + 'ReportEarly_events'}
forbidden = {prefix + 'reportJ', prefix + 'landEvents'}
if not required.issubset(calls) or forbidden.intersection(calls):
    raise SystemExit('FAIL: legacy reply still misses the early cached report/events')
print('PASS: linked legacy reply uses both early cached reports; per-key originals absent')
