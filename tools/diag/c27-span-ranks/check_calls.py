#!/usr/bin/env python3
"""Check the current linked reply, not just presence of the new module."""
import re
import subprocess
import sys

binary = sys.argv[1]
prefix = "lp_mochi_"

def body(symbol):
    return subprocess.run(["objdump", "-d", "--disassemble="+prefix+symbol, binary],
                          check=True, capture_output=True, text=True).stdout

checks = [
    ("List_mapTR_loop___at___00Mochi_Impl_Agent_ResolveOwn_groupedSpans_spec__0___lam__0",
     "Mochi_Impl_Agent_SpanRanks_prep", "Mochi_Impl_Agent_spanPrep"),
    ("Mochi_Impl_Agent_ReplanReplyFast_replyWith",
     "Mochi_Impl_Agent_SpanRanks_withTable", "Mochi_Impl_Agent_spanWith"),
    ("Mochi_Impl_Agent_SpanRanks_use",
     "Mochi_Impl_Agent_SpanRanks_inside", "Mochi_Impl_Agent_spanIn"),
]
for caller, wanted, forbidden in checks:
    text = body(caller)
    if prefix+wanted not in text or re.search(r"<"+prefix+forbidden+r"(?:>|\+)", text):
        raise SystemExit("FAIL: linked caller "+caller+" misses the proved span path")
print("PASS: linked groupedSpans/current reply use ranked preparation and linear spans")
