import json, os, sys, statistics
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, sig_body, unfoldable
S = sys.argv[1]
WS = os.path.expanduser("~/Documents/code/mochi-ws/ws/decl")
log = json.load(open(S+"/log.json")); bundle = json.load(open(S+"/bundle.json"))
i2p = {str(f["inode"]): f["path"] for f in bundle["files"]}
win = [c for c in log["changes"] if 1699 <= c["id"] <= 1898]
from collections import defaultdict
w2c = defaultdict(list)
for c in win:
    for w in c["writes"]:
        if len(w)==2 and w[0]=="f":
            p = i2p.get(w[1])
            if p and p[-1].endswith(".lean"): w2c[tuple(p)].append(c["id"])
shared = {k for k,v in w2c.items() if len(v)>1}

def split_counts(d):
    """Lines of a unit, attributed once each: the line carrying `:=` counts as
    signature, everything after it as body."""
    sig, body = sig_body(d)
    nsig = len(sig)
    nbody = max(len(body) - 1, 0)   # the `:=` line itself is already in sig
    return nsig, nbody

def measure(paths, label):
    L=U=C=SIG=PB=DB=0; per=[]; zero=[]
    for p in sorted(paths):
        f=os.path.join(WS,*p)
        if not os.path.exists(f): continue
        lines=[(i,l) for i,l in enumerate(open(f,"rb").read().split(b"\n"))]
        units,ctx=layer(list(p),lines); per.append(len(units))
        if not units: zero.append("/".join(p))
        L+=len(lines); C+=len(ctx)
        for k,o,d in units:
            U+=len(d.ids); s,b=split_counts(d); SIG+=s
            if unfoldable(d.kind): DB+=b
            else: PB+=b
    print(f"\n== {label} ==  ({len(paths)} files)")
    print(f"  declarations per file: median {statistics.median(per):.0f}, mean {statistics.mean(per):.1f}, max {max(per)}")
    print(f"  files with no declaration (pure context): {len(zero)}" + (f"  {zero}" if zero and len(zero)<5 else ""))
    print(f"  lines {L}:  in declarations {U} ({100*U/L:.0f}%)   context units {C} ({100*C/L:.0f}%)")
    print(f"  of the {U} declaration lines (sig+body attributed once each, sum {SIG+PB+DB}):")
    print(f"    signatures            {SIG:6d}  ({100*SIG/U:.0f}%)")
    print(f"    proof bodies          {PB:6d}  ({100*PB/U:.0f}%)   <- early cutoff hides these from dependents")
    print(f"    def/structure bodies  {DB:6d}  ({100*DB/U:.0f}%)   <- stay in the interface hash")
    print(f"  => share of ALL lines that early cutoff hides: {100*PB/L:.0f}%")

measure(set(w2c), "all .lean files the last 200 landings touched")
measure(shared, "the .lean files MORE THAN ONE landing wrote")
print("\n== the files more than one landing wrote, in order ==")
for p,v in sorted(w2c.items(), key=lambda kv:-len(kv[1])):
    if len(v)<2: continue
    f=os.path.join(WS,*p)
    lines=[(i,l) for i,l in enumerate(open(f,"rb").read().split(b"\n"))]
    units,ctx=layer(list(p),lines)
    print(f"  {len(v):2d} landings  {len(units):4d} decls  {len(lines):5d} lines  {100*len(ctx)/len(lines):3.0f}% context  {'/'.join(p)}")
