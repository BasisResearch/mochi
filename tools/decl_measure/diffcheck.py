"""Differential test: the Python port against Search.fileDecls itself.

Reference rows come from DeclDump.lean (`lean --run`, which calls
Mochi.Search.fileDecls). Compares name, kind, line and line count per
declaration, in order."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer
WS = os.path.expanduser("~/Documents/code/mochi-ws/ws/decl/spec")
ref = {}
for ln in open(sys.argv[1]):
    f, name, kind, line, nids = ln.rstrip("\n").split("\t")
    ref.setdefault(f, []).append((name, kind, int(line), int(nids)))
bad = 0
for f, rows in ref.items():
    raw = open(os.path.join(WS, f), "rb").read()
    lines = [(i, l) for i, l in enumerate(raw.split(b"\n"))]
    units, ctx = layer(f.split("/"), lines)
    mine = [(".".join(d.name), d.kind, d.line, len(d.ids)) for k, o, d in units]
    if mine == rows:
        print(f"MATCH  {f}  ({len(rows)} declarations)")
    else:
        bad += 1
        print(f"DIFFER {f}: reference {len(rows)} vs port {len(mine)}")
        for i in range(max(len(rows), len(mine))):
            a = rows[i] if i < len(rows) else None
            b = mine[i] if i < len(mine) else None
            if a != b: print(f"   ref={a}\n   port={b}")
print(f"\n{len(ref)-bad}/{len(ref)} files match exactly")
sys.exit(1 if bad else 0)
