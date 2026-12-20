"""W-M: stale flags under file-level versus interface-level read sets, and how
many landings are proof-only. Mochi's own landings 1699-1898, from a local
clone. Nothing touches production.

Arms, all on the same history:
  F  reads = the import closure of the files the landing wrote (what `land`
     computes today: "build graph: N imported file(s) added to the read set").
     Stale iff an unseen landing wrote any path in that closure.
  I  reads = the declarations the landing's own CHANGED declarations name.
     Stale iff an unseen landing changed the interface of one of them.
  I- the same with the proof body IN the hash: the control that isolates early
     cutoff. If I and I- agree, the unfoldable/proof split buys nothing.

Proof-only: a landing whose interface write set is empty on every .lean file it
wrote -- it rewrote proofs and nothing a dependent can observe.

Approximations, stated: the declaration name index and the import graph are
taken from the tree at 1898, not per change; a landing's base is the newest of
its deps.
"""
import json, os, sys, statistics
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, iface_of, iface_minus, used_by_keyed, iface_lines

S = sys.argv[1]
WS = os.path.expanduser("~/Documents/code/mochi-ws/ws/decl")
TEXT = os.path.join(S, "wm", "text")

log = json.load(open(S+"/log.json")); bundle = json.load(open(S+"/bundle.json"))
i2p = {str(f["inode"]): f["path"] for f in bundle["files"]}
chs = {c["id"]: c for c in log["changes"]}
order = [c["id"] for c in log["changes"] if c.get("landed")]
pos = {i:k for k,i in enumerate(order)}

_past = {}
def get_past(i):
    if i in _past: return _past[i]
    s=set(); st=list(chs[i]["deps"])
    while st:
        d=st.pop()
        if d in s or d not in chs: continue
        s.add(d); st.extend(chs[d]["deps"])
    _past[i]=s; return s

def wrote_paths(c):
    out=set()
    for w in c["writes"]:
        if len(w)==2 and w[0]=="f":
            p=i2p.get(w[1])
            if p: out.add(tuple(p))
    return out

def text_key(ch,p): return f"{ch}__{'/'.join(p).replace('/','_')}"
def get_layer(ch,p):
    f=os.path.join(TEXT,text_key(ch,p))
    if os.path.exists(f+".absent"): return ("absent",)
    if not os.path.exists(f): return None
    lines=[(i,l) for i,l in enumerate(open(f,"rb").read().split(b"\n"))]
    u,c=layer(list(p),lines)
    raw={i:l for i,l in lines}
    # strings are part of a definition's value, so hash them (see leanparse
    # .scan_comments_only); `Search.scan` drops them and made change 1887 look
    # like a proof-only landing when it edits a string literal inside a `def`.
    for _k,_o,d in u:
        d.code_lines = iface_lines(d, raw)
    return ({(k,o):d for k,o,d in u}, c)

def iwrites(before, after, f):
    """Keys whose value under `f` changed. `before`/`after` may be absent."""
    ua = before[0] if before and before[0]!="absent" and len(before)>1 else {}
    ub = after[0]  if after  and after[0]!="absent"  and len(after)>1  else {}
    out=set()
    for k in set(ua)|set(ub):
        if (f(ua[k]) if k in ua else None)!=(f(ub[k]) if k in ub else None): out.add(k)
    return out

# ---- repo-wide name index and import graph, from the 1898 tree ----
mod2path={}; allp=[]
for base in ("spec","tools","machine","viewer"):
    for root,_,fs in os.walk(os.path.join(WS,base)):
        if "/.lake/" in root+"/": continue
        for fn in fs:
            if fn.endswith(".lean"):
                p=tuple(os.path.relpath(os.path.join(root,fn),WS).split(os.sep)); allp.append(p)
                if p[0]=="spec": mod2path[".".join(list(p[1:-1])+[p[-1][:-5]])]=p
names=set(); imp={}; decls_by_file={}
for p in allp:
    raw=open(os.path.join(WS,*p),"rb").read()
    lines=[(i,l) for i,l in enumerate(raw.split(b"\n"))]
    u,_=layer(list(p),lines)
    decls_by_file[p]=[d for _,_,d in u]
    for k,o,d in u: names.add(tuple(d.name))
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

_vis={}
def vis_by_name(p):
    """The qualified names visible in `p`: those declared anywhere in its
    import closure, each mapped to the file that declares it. Resolving against
    every name in the repository instead was the bug of section 13."""
    if p in _vis: return _vis[p]
    m={}
    for q in closure([p]):
        for d in decls_by_file.get(q,[]): m.setdefault(tuple(d.name), q)
    _vis[p]=m; return m

# ---- per-landing write/read sets ----
WIN=[c for c in log["changes"] if 1699<=c["id"]<=1898 and c.get("landed")]
rec={}; incomplete=[]
for c in WIN:
    lf=sorted(p for p in wrote_paths(c) if p[-1].endswith(".lean"))
    if not lf: continue
    base=max(c["deps"]) if c["deps"] else None
    Wi=set(); Wm=set(); readsI=set(); miss=False
    for p in lf:
        b=get_layer(base,p) if base is not None else None
        a=get_layer(c["id"],p)
        if a is None or (base is not None and b is None): miss=True; continue
        wi=iwrites(b,a,iface_of); wm=iwrites(b,a,iface_minus)
        Wi|={(p,k) for k in wi}; Wm|={(p,k) for k in wm}
        ua = a[0] if len(a)>1 else {}
        changed_text = iwrites(b,a,lambda d: tuple(s.strip() for s in d.code_lines))
        vis = vis_by_name(p)
        for k in changed_text:
            if k in ua: readsI |= used_by_keyed(ua[k], vis)
    if miss: incomplete.append(c["id"])
    rec[c["id"]]={"base":base,"lean":lf,"Wi":Wi,"Wm":Wm,"readsI":readsI,
                  "F":closure([p for p in lf if p in imp])}

done=[i for i in rec if i not in incomplete]
print(f"Lean landings in window: {len(rec)};  fully collected: {len(done)};  incomplete: {len(incomplete)}")
if incomplete: print(f"  incomplete (texts still missing): {sorted(incomplete)[:12]}{' ...' if len(incomplete)>12 else ''}")
if not done: sys.exit(0)

# declaration-key -> landing that changed its interface
def flags(arm):
    out={}
    for i in done:
        mypast=get_past(i)
        unseen=[j for j in done if pos[j]<pos[i] and j!=i and j not in mypast]
        hit=set()
        if arm=="F":
            for j in unseen:
                if wrote_paths(chs[j]) & rec[i]["F"]: hit.add(j)
        else:
            key="Wi" if arm=="I" else "Wm"
            want=rec[i]["readsI"]
            for j in unseen:
                # did j change the interface of a declaration i read?
                if any((_path, k[0]) in want for _path,k in rec[j][key]): hit.add(j)
        out[i]=hit
    return out

def flagsF_all():
    """Arm F against EVERY unseen landing, not only the Lean ones: this is what
    `land` actually does today, and it is the number an agent sees."""
    out={}
    for i in done:
        mypast=get_past(i)
        hit={j for j in order if pos[j]<pos[i] and j!=i and j not in mypast
             and (wrote_paths(chs[j]) & rec[i]["F"])}
        out[i]=hit
    return out

# Both interface arms can only be witnessed by landings that wrote Lean, so the
# three-way comparison restricts arm F's witnesses the same way. fFall is arm F
# as it really behaves.
fF,fI,fM = flags("F"), flags("I"), flags("Im")
fFall = flagsF_all()
n=len(done)
def pc(d): return f"{sum(1 for v in d.values() if v)}/{n} ({100*sum(1 for v in d.values() if v)/n:.0f}%)"
print(f"\n== stale flags, same history, {n} landings, comparable unseen sets ==")
print(f"  arm F  (path / import closure) : {pc(fF)}")
print(f"  arm F, all witnesses (as today): {pc(fFall)}")
print(f"  arm I  (interface hash)        : {pc(fI)}")
print(f"  arm I- (proof body in the hash): {pc(fM)}")

print(f"\n== read set size ==")
print(f"  arm F  paths        : median {statistics.median([len(rec[i]['F']) for i in done]):.0f}  max {max(len(rec[i]['F']) for i in done)}")
rI=[len(rec[i]['readsI']) for i in done]
print(f"  arm I  declarations : median {statistics.median(rI):.0f}  max {max(rI)}")

po=[i for i in done if not rec[i]["Wi"]]
pom=[i for i in done if not rec[i]["Wm"]]
print(f"\n== proof-only landings (no interface write on any .lean file they wrote) ==")
print(f"  arm I  : {len(po)}/{n} ({100*len(po)/n:.0f}%)   {sorted(po)}")
print(f"  arm I- : {len(pom)}/{n} ({100*len(pom)/n:.0f}%)  <- would be 'no-op' even with the proof body hashed")
print(f"  => early cutoff turns {len(po)-len(pom)} landings into interface no-ops")

refines = [i for i in done if fI[i] - fFall[i]]
print(f"\n== refinement check (statement (c0): IStale -> Stale) ==")
print(f"  landings arm I flags that arm F does not: {len(refines)}  {sorted(refines)[:8]}")
json.dump({"n":n,"F":{str(k):sorted(v) for k,v in fF.items()},
           "I":{str(k):sorted(v) for k,v in fI.items()},
           "Im":{str(k):sorted(v) for k,v in fM.items()},
           "Fall":{str(k):sorted(v) for k,v in fFall.items()},
           "proof_only":sorted(po)}, open(S+"/wm_result.json","w"))
