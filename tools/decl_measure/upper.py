"""Arm F against an upper bound on arm I, all 60 Lean landings, reads keyed on
(file, name) -- the declaration key -- so the refinement of statement (c0)
holds by construction. No store replay."""
import json, os, sys, statistics
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, used_by_keyed
S = sys.argv[1]
WS = os.path.expanduser("~/Documents/code/mochi-ws/ws/decl")
log=json.load(open(S+"/log.json")); bundle=json.load(open(S+"/bundle.json"))
i2p={str(f["inode"]):f["path"] for f in bundle["files"]}
chs={c["id"]:c for c in log["changes"]}
order=[c["id"] for c in log["changes"] if c.get("landed")]; pos={i:k for k,i in enumerate(order)}
_p={}
def past(i):
    if i in _p: return _p[i]
    s=set(); st=list(chs[i]["deps"])
    while st:
        d=st.pop()
        if d in s or d not in chs: continue
        s.add(d); st.extend(chs[d]["deps"])
    _p[i]=s; return s
def wrote(c):
    o=set()
    for w in c["writes"]:
        if len(w)==2 and w[0]=="f":
            p=i2p.get(w[1])
            if p: o.add(tuple(p))
    return o
mod2path={}; allp=[]
for b in ("spec","tools","machine","viewer"):
    for root,_,fs in os.walk(os.path.join(WS,b)):
        if "/.lake/" in root+"/": continue
        for fn in fs:
            if fn.endswith(".lean"):
                p=tuple(os.path.relpath(os.path.join(root,fn),WS).split(os.sep)); allp.append(p)
                if p[0]=="spec": mod2path[".".join(list(p[1:-1])+[p[-1][:-5]])]=p
decls={}; imp={}
for p in allp:
    raw=open(os.path.join(WS,*p),"rb").read()
    u,_=layer(list(p),[(i,l) for i,l in enumerate(raw.split(b"\n"))])
    decls[p]=[d for _,_,d in u]
    ims=[]
    for line in raw.split(b"\n"):
        s=line.strip()
        if s.startswith(b"import "):
            m=s[7:].strip().decode("utf-8","replace")
            if m in mod2path: ims.append(mod2path[m])
    imp[p]=ims
def closure(ps):
    seen,st=set(),list(ps)
    while st:
        q=st.pop()
        if q in seen: continue
        seen.add(q); st.extend(imp.get(q,[]))
    return seen
_v={}
def vis_by_name(p):
    if p in _v: return _v[p]
    m={}
    for q in closure([p]):
        for d in decls.get(q,[]): m.setdefault(tuple(d.name), q)
    _v[p]=m; return m
WIN=[c for c in log["changes"] if 1699<=c["id"]<=1898 and c.get("landed")]
rec={}
for c in WIN:
    lf=sorted(p for p in wrote(c) if p[-1].endswith(".lean") and p in decls)
    if not lf: continue
    reads=set()
    for p in lf:
        m=vis_by_name(p)
        for d in decls[p]: reads |= used_by_keyed(d, m)
    rec[c["id"]]={"lean":lf,"F":closure(lf),"readsI":reads}
ids=sorted(rec); n=len(ids)
fF={}; fU={}
for i in ids:
    mp=past(i)
    unseen=[j for j in order if pos[j]<pos[i] and j!=i and j not in mp]
    fF[i]={j for j in unseen if wrote(chs[j]) & rec[i]["F"]}
    files_read={f for f,_ in rec[i]["readsI"]}
    fU[i]={j for j in unseen if wrote(chs[j]) & files_read}
nF=sum(1 for i in ids if fF[i]); nU=sum(1 for i in ids if fU[i])
rF=[len(rec[i]['F']) for i in ids]; rI=[len(rec[i]['readsI']) for i in ids]
fr=[len({f for f,_ in rec[i]['readsI']}) for i in ids]
print(f"Lean landings: {n} (all; no sampling, no replay)")
print(f"\n== read set ==")
print(f"  arm F  paths        : median {statistics.median(rF):.0f}  max {max(rF)}")
print(f"  arm I  declarations : median {statistics.median(rI):.0f}  max {max(rI)}")
print(f"  arm I  distinct files those declarations live in: median {statistics.median(fr):.0f}  max {max(fr)}")
print(f"\n== stale flags ==")
print(f"  arm F       : {nF}/{n}  ({100*nF/n:.0f}%)")
print(f"  arm I-upper : {nU}/{n}  ({100*nU/n:.0f}%)")
print(f"  -> granularity alone removes {nF-nU} of {nF} flags ({100*(nF-nU)/max(nF,1):.0f}%)")
extra=[i for i in ids if fU[i]-fF[i]]
print(f"\n  refinement check (c0): landings I-upper flags that F does not: {len(extra)} {extra}")
json.dump({"F":{str(k):sorted(v) for k,v in fF.items()},"Iupper":{str(k):sorted(v) for k,v in fU.items()},
           "readsF":{str(i):len(rec[i]['F']) for i in ids},"readsI":{str(i):len(rec[i]['readsI']) for i in ids},
           "readsIfiles":{str(i):len({f for f,_ in rec[i]['readsI']}) for i in ids}}, open(S+"/wm_upper.json","w"))
