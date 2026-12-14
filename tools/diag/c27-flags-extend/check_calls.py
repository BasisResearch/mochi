#!/usr/bin/env python3
"""Check actual nonlinear staleness callers, including the independent test oracle."""
import re
import subprocess
import sys

def edges(binary, symbol):
    out = subprocess.run(
        ["objdump", "-d", "--disassemble=" + symbol, binary],
        check=True, capture_output=True, text=True).stdout
    return re.findall(r"\b(?:call|jmp)\s+[^<\n]*<([^>]+)>", out)

prefix = "lp_mochi_Mochi_Impl_Agent_"
binary = sys.argv[1]
old = "--old" in sys.argv[2:]
caller = prefix + "ResolveThin_stale"
target = prefix + ("ResolveReach_staleMemo" if old else "StaleUnseen_memo")
actual = edges(binary, caller)
assert target in actual, (caller, target, actual)
other = prefix + ("StaleUnseen_memo" if old else "ResolveReach_staleMemo")
assert other not in actual, (caller, other, actual)
if not old:
    if len(sys.argv) > 2:
        oracle = edges(sys.argv[2], "lp_flagsextend_FlagMemoBaseline_memo")
        assert prefix + "ResolveReach_staleMemo" in oracle, oracle
        assert prefix + "StaleUnseen_memo" not in oracle, oracle
print("PASS: linked nonlinear caller uses " + target + ("; independent old oracle checked" if not old and len(sys.argv) > 2 else ""))
