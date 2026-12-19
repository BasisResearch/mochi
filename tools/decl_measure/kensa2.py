"""What kind of declarations L367 and L374 both touched, and whether anything
other than per-declaration write sets would have separated them."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, iface_of, sig_body, unfoldable, PROOF_KINDS
S = sys.argv[1]
FILES = ["lean-core/Kensa/Dom/BufSeg.lean","lean-x64/Kensa/X64/Isa.lean","lean-x64/Kensa/X64/Prod.lean"]
def units_of(v, rel):
    f = os.path.join(S,"kensa",v,rel.replace("/","_"))
    lines=[(i,l) for i,l in enumerate(open(f,"rb").read().split(b"\n"))]
    u,c=layer(rel.split("/"),lines); return {(k,o):d for k,o,d in u}
def text_of(d): return tuple(s.strip() for s in d.code_lines)
def ch(a,b,f):
    out=set()
    for k in set(a)|set(b):
        if (f(a[k]) if k in a else None)!=(f(b[k]) if k in b else None): out.add(k)
    return out

tot_proof=tot_def=0
tot_sigsame=0
for rel in FILES:
    b339,b350=units_of("339",rel),units_of("350",rel)
    v367,v374=units_of("367",rel),units_of("374",rel)
    both = ch(b339,v367,text_of) & ch(b350,v374,text_of)
    print(f"=== {rel}: {len(both)} declarations touched by both ===")
    kinds={}
    sig_same=[]
    for k in sorted(both):
        d367=v367.get(k); d374=v374.get(k); dbase=b339.get(k)
        src = d367 or d374 or dbase
        if src is None: kinds["(deleted on both sides)"]=kinds.get("(deleted on both sides)",0)+1; continue
        kind=src.kind
        kinds[kind]=kinds.get(kind,0)+1
        if d367 and d374:
            s3,_=sig_body(d367); s4,_=sig_body(d374)
            if tuple(x.strip() for x in s3)==tuple(x.strip() for x in s4):
                sig_same.append((k,kind))
    for kd,n in sorted(kinds.items(),key=lambda kv:-kv[1]): print(f"    {n:3d}  {kd}")
    np=sum(n for kd,n in kinds.items() if kd in PROOF_KINDS)
    nd=sum(n for kd,n in kinds.items() if kd not in PROOF_KINDS)
    tot_proof+=np; tot_def+=nd
    print(f"    -> {np} theorem-like, {nd} definition-like")
    ps=[ (k,kd) for k,kd in sig_same if kd in PROOF_KINDS ]
    tot_sigsame+=len(ps)
    print(f"    both sides kept the SAME statement, only the proof differs: {len(ps)}"
          + ("  " + ", ".join('.'.join(k[0]) for k,_ in ps[:5]) if ps else ""))
    print()
print(f"TOTAL across the three files: {tot_proof} theorem-like, {tot_def} definition-like")
print(f"  of the theorem-like, {tot_sigsame} have the same statement on both sides")
print(f"  -> those {tot_sigsame} are what P4 (proof-irrelevant merge) would resolve;")
print(f"     the other {tot_proof - tot_sigsame + tot_def} are genuine semantic overlap.")
