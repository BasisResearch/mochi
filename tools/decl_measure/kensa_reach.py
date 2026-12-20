"""Does D3's early-cutoff and discrimination-tree work pay off on KENSA?

On Mochi's own store it did not (docs/decl-redesign.md section 18): arm I-minus
equalled arm I, no landing was proof-only, and none added a @[simp] lemma. The
hypothesis was that a proof-heavy repository would look different. Kensa is the
test: a verified x86 semantics, about 415 changes.

This pass needs no store replay -- it uses `mochi log --json` from the local
clone plus the forge tree's inode-to-path map.
"""
import json, os, sys, statistics
from collections import defaultdict
S = sys.argv[1]
log = json.load(open(S + "/kensa-log.json"))
i2p = {}
for line in open(S + "/kensa-inodes.tsv"):
    a, b = line.rstrip("\n").split("\t", 1)
    i2p[a] = b
chs = {c["id"]: c for c in log["changes"]}
landed = [c for c in log["changes"] if c.get("landed")]
print(f"kensa: {len(log['changes'])} changes, {len(landed)} landed, "
      f"{len(i2p)} files in the tree ({sum(1 for p in i2p.values() if p.endswith('.lean'))} .lean)")

def wrote(c):
    out, unknown = set(), 0
    for w in c["writes"]:
        if len(w) == 2 and w[0] == "f":
            p = i2p.get(w[1])
            if p is None: unknown += 1
            else: out.add(p)
    return out, unknown

WIN = landed[-200:] if len(landed) > 200 else landed
print(f"window: the last {len(WIN)} landed changes "
      f"({WIN[0]['id']}-{WIN[-1]['id']})")

lean_landings, unknown_only, no_lean = [], [], []
pairs = 0
for c in WIN:
    w, unk = wrote(c)
    lf = sorted(p for p in w if p.endswith(".lean"))
    pairs += len(lf)
    if lf: lean_landings.append((c["id"], lf))
    elif unk: unknown_only.append(c["id"])
    else: no_lean.append(c["id"])
n = len(WIN)
print(f"\n== reach ==")
print(f"  touch >=1 .lean file : {len(lean_landings):3d}  ({100*len(lean_landings)/n:.0f}%)")
print(f"  only unknown inodes  : {len(unknown_only):3d}   <- upper bound adds these")
print(f"  touch no .lean file  : {len(no_lean):3d}")
print(f"  (change, .lean) pairs: {pairs}")
if lean_landings:
    per = sorted(len(lf) for _, lf in lean_landings)
    print(f"  .lean files per Lean landing: median {statistics.median(per):.0f}, max {max(per)}")

w2c = defaultdict(list)
for cid, lf in lean_landings:
    for p in lf: w2c[p].append(cid)
shared = {k: v for k, v in w2c.items() if len(v) > 1}
print(f"\n== where per-declaration merge could act ==")
print(f"  .lean files touched           : {len(w2c)}")
print(f"  written by more than 1 landing: {len(shared)}")
for k, v in sorted(shared.items(), key=lambda kv: -len(kv[1]))[:8]:
    print(f"    {len(v):2d} landings  {k}")
