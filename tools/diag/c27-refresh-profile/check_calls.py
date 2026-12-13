#!/usr/bin/env python3
"""Verify the linked replacements, including their precompiled callers."""
import subprocess
import sys

binary, = sys.argv[1:]
prefix = "lp_mochi_Mochi_"

def body(name):
    symbol = prefix + name
    text = subprocess.check_output(["objdump", "-d", "--disassemble=" + symbol, binary], text=True)
    assert "<" + symbol + ">:" in text, symbol
    return text

for caller, callee in [
    ("Impl_Fast_FState_land", "Impl_Fast_FState_landMapD"),
    ("Impl_Agent_runAOnGRR", "Impl_Agent_refreshActsOnRKOpen"),
    ("Impl_Agent_runAOnGRRS", "Impl_Agent_refreshActsOnRKOpen"),
    ("Impl_Agent_refreshActsOnRKOpen", "Impl_Agent_refreshOnFIKRows"),
    ("Impl_Agent_refreshOnFIKRows", "Impl_Agent_openRowsWithY"),
]:
    assert prefix + callee + ">" in body(caller), (caller, callee)
    print(caller + " -> " + callee)

text = body("Impl_Agent_openRowsWithY")
for name in ["fileItem", "treeItem", "droppedItem", "landingItemOnW"]:
    assert prefix + "Impl_Agent_" + name + ">" not in text, name
print("openRowsWith: no discarded item rendering calls")
