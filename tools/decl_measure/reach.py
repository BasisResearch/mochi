"""How far the per-declaration redesign can reach on Mochi's own last 200
landings, from data that needs no server call: `mochi log --json` on a local
clone plus the forge's inode->path map at head."""
import json, sys
S = sys.argv[1]
log = json.load(open(S + "/log.json"))
bundle = json.load(open(S + "/bundle.json"))
i2p = {str(f["inode"]): f["path"] for f in bundle["files"]}
win = [c for c in log["changes"] if 1699 <= c["id"] <= 1898]

def cls(c):
    lean = unk = other = 0
    for w in c["writes"]:
        if len(w) != 2 or w[0] != "f": continue
        p = i2p.get(w[1])
        if p is None: unk += 1
        elif p[-1].endswith(".lean"): lean += 1
        else: other += 1
    return lean, unk, other

sure_lean = [c for c in win if cls(c)[0] > 0]
maybe = [c for c in win if cls(c)[0] == 0 and cls(c)[1] > 0]
none_lean = [c for c in win if cls(c)[0] == 0 and cls(c)[1] == 0]
print(f"window 1699-1898: {len(win)} landings")
print(f"  touch >=1 .lean file (certain):       {len(sure_lean):3d}  ({100*len(sure_lean)/len(win):.0f}%)")
print(f"  no known .lean, some unknown inode:   {len(maybe):3d}   <- upper bound adds these")
print(f"  touch no .lean file at all:           {len(none_lean):3d}")
print(f"  => reach is between {100*len(sure_lean)/len(win):.0f}% and {100*(len(sure_lean)+len(maybe))/len(win):.0f}% of landings")
pairs = sum(cls(c)[0] for c in win)
print(f"  (change, .lean file) pairs to measure: {pairs}")
# how many lean files per lean-touching landing
import statistics
per = sorted(cls(c)[0] for c in sure_lean)
print(f"  .lean files per Lean landing: median {statistics.median(per):.0f}, max {max(per)}")
# concurrency: do two landings in the window write the same lean file?
from collections import defaultdict
w2c = defaultdict(list)
for c in win:
    for w in c["writes"]:
        if len(w)==2 and w[0]=="f":
            p = i2p.get(w[1])
            if p and p[-1].endswith(".lean"): w2c[tuple(p)].append(c["id"])
shared = {k: v for k, v in w2c.items() if len(v) > 1}
print(f"  .lean files written by >1 landing in the window: {len(shared)} of {len(w2c)}")
top = sorted(shared.items(), key=lambda kv: -len(kv[1]))[:5]
for k, v in top: print(f"    {'/'.join(k)}: {len(v)} landings")
