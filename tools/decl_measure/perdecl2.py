"""Per-declaration read sets and dependents, with name resolution restricted to
each file's import closure (the fix). Supersedes the first pass, whose numbers
were inflated by local variables and binders resolving to unrelated global
declarations of the same name."""
import os, sys, statistics
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, used_by_keyed
WS = os.path.expanduser("~/Documents/code/mochi-ws/ws/decl")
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
def vis(p):
    if p in _v: return _v[p]
    m={}
    for q in closure([p]):
        for d in decls.get(q,[]): m.setdefault(tuple(d.name), q)
    _v[p]=m; return m
uses={}
for p,ds in decls.items():
    m=vis(p)
    for d in ds: uses[(p,tuple(d.name))]=used_by_keyed(d,m)
sizes=[len(v) for v in uses.values()]
print(f"{len(uses)} declarations in {len(decls)} files")
print(f"\ndeclarations named by ONE declaration (arm I read set of a one-declaration change):")
print(f"  median {statistics.median(sizes):.0f}  mean {statistics.mean(sizes):.1f}  p90 {statistics.quantiles(sizes,n=10)[-1]:.0f}  max {max(sizes)}")
print(f"  share <= 20: {100*sum(1 for s in sizes if s<=20)/len(sizes):.0f}%   <= 50: {100*sum(1 for s in sizes if s<=50)/len(sizes):.0f}%")
rev={}
for k,s in uses.items():
    for m in s: rev.setdefault(m,set()).add(k)
dep=[len(rev.get(k,())) for k in uses]
print(f"\ndependents of ONE declaration (the other term of bound (e)):")
print(f"  median {statistics.median(dep):.0f}  mean {statistics.mean(dep):.1f}  p90 {statistics.quantiles(dep,n=10)[-1]:.0f}  max {max(dep)}")
print(f"  share with 0 dependents: {100*sum(1 for x in dep if x==0)/len(dep):.0f}%")
print("  most depended-on:")
for k,v in sorted(rev.items(),key=lambda kv:-len(kv[1]))[:8]:
    print(f"    {len(v):5d}  {'.'.join(k[1])}   ({'/'.join(k[0])})")
