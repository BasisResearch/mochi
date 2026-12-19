"""What a read set costs PER DECLARATION, which is the quantity the cost bound
(statement (e)) is actually about. Zero server calls; tree at 1898."""
import os, sys, statistics, json
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, raw_tokens, components
WS = os.path.expanduser("~/Documents/code/mochi-ws/ws/decl")
S = sys.argv[1]

def tokens_of(d):
    out=[]
    for code in d.code_lines:
        for t in raw_tokens(code):
            if t[0:1].isdigit(): continue
            n=components(t)
            if n: out.append(tuple(n))
    return out
def prefixes(n): return [tuple(n[:k]) for k in range(len(n)+1)]
def scopes(d):
    ps=prefixes(d.ns)+prefixes(list(d.name)[:-1]); out=list(ps)
    for o in d.opens:
        for p in ps: out.append(tuple(list(p)+list(o)))
    return out

lean=[]
for base in ("spec","tools","machine","viewer"):
    for root,_,fs in os.walk(os.path.join(WS,base)):
        if "/.lake/" in root+"/": continue
        for fn in fs:
            if fn.endswith(".lean"):
                lean.append(tuple(os.path.relpath(os.path.join(root,fn),WS).split(os.sep)))
decls={}; name2={}
for p in lean:
    lines=[(i,l) for i,l in enumerate(open(os.path.join(WS,*p),"rb").read().split(b"\n"))]
    u,_=layer(list(p),lines); decls[p]=u
    for k,o,d in u: name2.setdefault(tuple(d.name),(p,d))

# per-declaration read set and the reverse graph
uses={}
for p,u in decls.items():
    for k,o,d in u:
        sc=scopes(d); s=set()
        for t in tokens_of(d):
            for pfx in sc:
                c=tuple(list(pfx)+list(t))
                if c in name2 and c!=tuple(d.name): s.add(c); break
        uses[tuple(d.name)]=s
sizes=[len(v) for v in uses.values()]
print(f"{len(uses)} declarations")
print(f"declarations named by ONE declaration (arm I read set of a one-declaration change):")
qs=statistics.quantiles(sizes,n=10)
print(f"  median {statistics.median(sizes):.0f}   mean {statistics.mean(sizes):.1f}   p90 {qs[-1]:.0f}   max {max(sizes)}")
print(f"  share with <= 20: {100*sum(1 for s in sizes if s<=20)/len(sizes):.0f}%")
print(f"  share with <= 50: {100*sum(1 for s in sizes if s<=50)/len(sizes):.0f}%")

# dependents: the other half of statement (e)
rev={}
for n,s in uses.items():
    for m in s: rev.setdefault(m,set()).add(n)
dep=[len(rev.get(n,())) for n in uses]
print(f"\ndependents of ONE declaration (the other term of the cost bound (e)):")
print(f"  median {statistics.median(dep):.0f}   mean {statistics.mean(dep):.1f}   p90 {statistics.quantiles(dep,n=10)[-1]:.0f}   max {max(dep)}")
print(f"  share with 0 dependents: {100*sum(1 for x in dep if x==0)/len(dep):.0f}%")
top=sorted(rev.items(),key=lambda kv:-len(kv[1]))[:8]
print("  most depended-on declarations:")
for n,v in top: print(f"    {len(v):5d}  {'.'.join(n)}")

# and the comparison that matters for (e'): import closure of ONE file
mod2path={}
for p in lean:
    if p[0]=="spec": mod2path[".".join(list(p[1:-1])+[p[-1][:-5]])]=p
imp={}
for p in lean:
    ims=[]
    for line in open(os.path.join(WS,*p),"rb").read().split(b"\n"):
        s=line.strip()
        if s.startswith(b"import "):
            m=s[7:].strip().decode("utf-8","replace")
            if m in mod2path: ims.append(mod2path[m])
    imp[p]=ims
def clos(p):
    seen,st=set(),[p]
    while st:
        q=st.pop()
        if q in seen: continue
        seen.add(q); st.extend(imp.get(q,[]))
    return seen
cl=[len(clos(p)) for p in decls]
print(f"\nimport closure of ONE .lean file (arm F's read set for a one-line change):")
print(f"  median {statistics.median(cl):.0f}   mean {statistics.mean(cl):.0f}   max {max(cl)}")
