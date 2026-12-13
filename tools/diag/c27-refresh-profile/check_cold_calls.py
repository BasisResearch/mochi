#!/usr/bin/env python3
"""Verify both cold flags callers select the proved byte-array/hash loader."""
import subprocess
import sys
binary, = sys.argv[1:]

def body(symbol):
    text = subprocess.check_output(["objdump", "-d", "--disassemble=" + symbol, binary], text=True)
    assert "<" + symbol + ">:" in text, symbol
    return text

for caller, callee in [
    ("lp_mochi_rowsFor___lam__0", "lp_mochi_Mochi_Impl_Agent_loadRowsHashB"),
    ("lp_mochi_flagsTable", "lp_mochi_Mochi_Impl_Agent_loadRowsHashB"),
    ("lp_mochi_Mochi_Impl_Agent_loadRowsHashB", "lp_mochi_Mochi_Impl_Fast_readFramesB"),
    ("lp_mochi_Mochi_Impl_Agent_loadRowsHashB", "lp_mochi_Mochi_Impl_Fast_buildObjectsHash"),
    ("lp_mochi_Mochi_Impl_Agent_loadRowsHashB", "lp_mochi_Mochi_Impl_Agent_bootHashFold"),
    ("lp_mochi_Mochi_Impl_Agent_bootHashFold", "lp_mochi_Mochi_Impl_Agent_bootHashStep"),
    ("lp_mochi_Mochi_Impl_Agent_bootHashStep", "lp_mochi_Mochi_Impl_Fast_FState_replayHashStep"),
]:
    assert callee + ">" in body(caller), (caller, callee)
    print(caller + " -> " + callee)
