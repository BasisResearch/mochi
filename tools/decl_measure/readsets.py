"""Prediction 2 of docs/decl-redesign.md section 12, measured with no server call:
how big is a landing's read set at path granularity (arm F, today: the import
closure) versus at declaration granularity (arm I: the declarations its own
declarations actually name)?

Name resolution follows Mochi's own rule, `Search.Decl.scopes`: a token `t`
written in declaration `d` can name `p ++ t` for `p` a prefix of `d`'s
namespace, a prefix of `d`'s own name's namespace, or such a prefix followed by
an opened namespace.

Approximation, stated plainly: every landing is measured against the tree at
1898, not against its own base. Files changed across the window, so a
landing's real read set differs; for read-set SIZE statistics this is a proxy,
and the per-landing numbers should not be quoted individually.
"""
import json, os, sys, statistics
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, raw_tokens, components  # noqa: E402

S = sys.argv[1]
WS = os.path.expanduser("~/Documents/code/mochi-ws/ws/decl")

def tokens_of(decl):
    out = []
    for code in decl.code_lines:
        for t in raw_tokens(code):
            if t[0:1].isdigit(): continue
            n = components(t)
            if n: out.append(tuple(n))
    return out

def prefixes(n):
    return [tuple(n[:k]) for k in range(len(n) + 1)]

def scopes(decl):
    ps = prefixes(decl.ns) + prefixes(list(decl.name)[:-1])
    out = list(ps)
    for o in decl.opens:
        for p in ps: out.append(tuple(list(p) + list(o)))
    return out

# ---- 1. index every .lean file of the checkout ----
lean = []
for base in ("spec", "tools", "machine", "viewer"):
    for root, _, fs in os.walk(os.path.join(WS, base)):
        if "/.lake/" in root + "/": continue
        for fn in fs:
            if fn.endswith(".lean"):
                full = os.path.join(root, fn)
                lean.append(tuple(os.path.relpath(full, WS).split(os.sep)))
print(f"indexing {len(lean)} .lean files of the 1898 checkout")

decls_by_file = {}
name2decl = {}
for p in lean:
    f = os.path.join(WS, *p)
    try: raw = open(f, "rb").read()
    except OSError: continue
    lines = [(i, l) for i, l in enumerate(raw.split(b"\n"))]
    units, ctx = layer(list(p), lines)
    decls_by_file[p] = units
    for k, o, d in units:
        name2decl.setdefault(tuple(d.name), (p, d))
print(f"  {sum(len(v) for v in decls_by_file.values())} declarations, "
      f"{len(name2decl)} distinct qualified names")

# ---- 2. import graph (today's read set is the import closure) ----
mod2path = {}
for p in lean:
    if p[0] == "spec":
        mod = ".".join(list(p[1:-1]) + [p[-1][:-5]])
        mod2path[mod] = p
imports = {}
for p in lean:
    f = os.path.join(WS, *p)
    ims = []
    for line in open(f, "rb").read().split(b"\n"):
        s = line.strip()
        if s.startswith(b"import "):
            m = s[7:].strip().decode("utf-8", "replace")
            if m in mod2path: ims.append(mod2path[m])
    imports[p] = ims

def closure(ps):
    seen, stack = set(), list(ps)
    while stack:
        q = stack.pop()
        if q in seen: continue
        seen.add(q)
        stack.extend(imports.get(q, []))
    return seen

# ---- 3. per-landing read sets ----
log = json.load(open(S + "/log.json")); bundle = json.load(open(S + "/bundle.json"))
i2p = {str(f["inode"]): f["path"] for f in bundle["files"]}
win = [c for c in log["changes"] if 1699 <= c["id"] <= 1898]

rowsF, rowsI, rows = [], [], []
for c in win:
    wrote = []
    for w in c["writes"]:
        if len(w) == 2 and w[0] == "f":
            q = i2p.get(w[1])
            if q and q[-1].endswith(".lean"): wrote.append(tuple(q))
    wrote = [q for q in wrote if q in decls_by_file]
    if not wrote: continue
    F = closure(wrote)
    used = set()
    for q in wrote:
        for k, o, d in decls_by_file[q]:
            sc = scopes(d)
            for t in tokens_of(d):
                for pfx in sc:
                    cand = tuple(list(pfx) + list(t))
                    if cand in name2decl and cand != tuple(d.name):
                        used.add(cand); break
    rowsF.append(len(F)); rowsI.append(len(used))
    rows.append((c["id"], len(wrote), len(F), len(used)))

print(f"\n{len(rows)} landings in the window write a .lean file present at 1898")
print(f"  arm F, read set = import closure (paths):")
print(f"    median {statistics.median(rowsF):.0f}   mean {statistics.mean(rowsF):.0f}   max {max(rowsF)}")
print(f"  arm I, read set = declarations named (keys):")
print(f"    median {statistics.median(rowsI):.0f}   mean {statistics.mean(rowsI):.0f}   max {max(rowsI)}")
print(f"\n  prediction 2 asked: is arm I's median under 20?  -> {'YES' if statistics.median(rowsI) < 20 else 'NO'} ({statistics.median(rowsI):.0f})")
print(f"\n  largest 10 landings by import closure:")
for r in sorted(rows, key=lambda r: -r[2])[:10]:
    print(f"    L{r[0]}  {r[1]:2d} lean files  F={r[2]:4d} paths  I={r[3]:4d} decls")
