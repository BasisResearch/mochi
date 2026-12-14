#!/usr/bin/env python3
"""Verify the native cold replay reaches the certified shared-history join."""
import subprocess
import sys
binary, = sys.argv[1:]
def body(symbol):
    text = subprocess.check_output(["objdump", "-d", "--disassemble=" + symbol, binary], text=True)
    assert "<" + symbol + ">:" in text, symbol
    return text
pairs = [
 ("lp_mochi_rowsFor___lam__0", "lp_mochi_Mochi_Impl_Agent_loadRowsTreeB"),
 ("lp_mochi_flagsTable", "lp_mochi_Mochi_Impl_Agent_loadRowsTreeB"),
 ("lp_mochi_Mochi_Impl_Agent_loadRowsTreeB", "lp_mochi_Mochi_Impl_Fast_readFramesB"),
 ("lp_mochi_Mochi_Impl_Agent_loadRowsTreeB", "lp_mochi_Mochi_Impl_Fast_buildObjectsHash"),
 ("lp_mochi_Mochi_Impl_Agent_loadRowsTreeB", "lp_mochi_Mochi_Impl_Agent_bootTreeFold___redArg"),
 ("lp_mochi_Mochi_Impl_Agent_bootTreeFold___redArg", "lp_mochi_Mochi_Impl_Agent_bootTreeStep___redArg"),
 ("lp_mochi_Mochi_Impl_Agent_bootTreeStep___redArg", "lp_mochi_Mochi_Impl_Fast_FState_landShared___redArg"),
 ("lp_mochi_Mochi_Impl_Fast_FState_landShared___redArg", "lp_mochi_Mochi_Impl_Fast_FState_landMapShared___redArg"),
 ("lp_mochi_Mochi_Impl_Fast_FState_landMapShared___redArg", "lp_mochi_List_foldl___at___00Mochi_Impl_Fast_FState_landMapShared_spec__1"),
 ("lp_mochi_List_foldl___at___00Mochi_Impl_Fast_FState_landMapShared_spec__1", "lp_mochi_Mochi_Impl_Fast_FState_mergeShared___redArg"),
 ("lp_mochi_Mochi_Impl_Fast_FState_mergeShared___redArg", "lp_mochi_Mochi_Impl_Fast_FRC_joinShared___redArg"),
 ("lp_mochi_Mochi_Impl_Fast_FRC_joinShared___redArg", "lp_mochi_Mochi_Impl_Fast_FL_join"),
]
pairs.extend([
 ("lp_mochi_Mochi_Impl_Agent_bootTreeStep___redArg", "lp_mochi_Mochi_Impl_Agent_lastRowCached"),
 ("lp_mochi_Mochi_Impl_Agent_lastRowCached", "lp_mochi_Mochi_Impl_TreeK_flattenCached"),
 ("lp_mochi_Mochi_Impl_TreeK_flattenCached", "lp_mochi_Mochi_Impl_TreeK_placesCacheGo"),
 ("lp_mochi_Mochi_Impl_TreeK_placesCacheGo", "lp_mochi_Mochi_Impl_TreeK_cachedGroup"),
])
for caller, callee in pairs:
    assert callee + ">" in body(caller), (caller, callee)
    print(caller + " -> " + callee)
# FL.sameHistory and FL.joinShared are inlined here. Both the pointer branch
# and the exact List Nat comparison fallback must survive linking.
shared = body("lp_mochi_Mochi_Impl_Fast_FRC_joinShared___redArg")
assert "List_beq" in shared
assert "cmp" in shared
print("linked shared-history comparison and original merge fallback PASS")

cached = body("lp_mochi_Mochi_Impl_TreeK_cachedGroup")
assert "instDecidableEqList" in cached and "cmp" in cached
assert "lp_mochi_Mochi_Impl_TreeK_groupPlace>" in cached
print("linked certified tree cache, exact history equality and original group fallback PASS")
