"""The done-when of K-decl-read-write-sets, answered directly.

Kensa's L374 conflicts with L367 in three files; today that is three file
conflicts. Under declaration-level write sets the file conflicts only where the
two sides changed the SAME declaration. This compares the two sides'
changed-declaration sets, per file, from `mochi show --at N PATH` on a local
clone of the kensa store (no server call, no landing).

Facts from the Kensa coordinator (relayed by the lead): L367 by kensa-bufseg,
newest dep 339, landed from ws kensa-bufseg-ro5 (base 340); L374 by kensa-core,
newest dep 350, from ws kensa-core-slot merged by hand onto 351.

Caveats, stated because they bound what this shows:
 - the two sides are measured against their own bases (339 and 350). Where the
   bases already differ on a file, the drift is reported and the comparison for
   that file is not exact.
 - L374's tree was hand-merged onto 351, so its diff may include 351's content.
 - arm S (line spans) is approximated by "the declaration's text changed": for a
   contiguous declaration a span change and a text change coincide.
"""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, iface_of, iface_minus

S = sys.argv[1]
FILES = ["lean-core/Kensa/Dom/BufSeg.lean",
         "lean-x64/Kensa/X64/Isa.lean",
         "lean-x64/Kensa/X64/Prod.lean"]

def units_of(view, rel):
    f = os.path.join(S, "kensa", view, rel.replace("/", "_"))
    if not os.path.exists(f) or os.path.getsize(f) == 0: return None
    lines = [(i, l) for i, l in enumerate(open(f, "rb").read().split(b"\n"))]
    units, ctx = layer(rel.split("/"), lines)
    return {(k, o): d for k, o, d in units}, ctx, len(lines)

def changed(a, b, f):
    if a is None or b is None: return None
    ua, ub = a[0], b[0]
    out = set()
    for key in set(ua) | set(ub):
        x = f(ua[key]) if key in ua else None
        y = f(ub[key]) if key in ub else None
        if x != y: out.add(key)
    return out

def text_of(d): return tuple(s.strip() for s in d.code_lines)
def nm(k): return ".".join(k[0])

print("=== the three files, as L367 left them ===")
for rel in FILES:
    u = units_of("367", rel)
    print(f"  {rel:42s} {len(u[0]):4d} declarations  {u[2]:5d} lines  {100*len(u[1])/u[2]:3.0f}% context" if u else f"  {rel:42s} MISSING")
print()

verdict = []
for rel in FILES:
    b339, b350 = units_of("339", rel), units_of("350", rel)
    v367, v374 = units_of("367", rel), units_of("374", rel)
    print(f"=== {rel} ===")
    if any(x is None for x in (b339, b350, v367, v374)):
        have = [n for n, x in (("339",b339),("350",b350),("367",v367),("374",v374)) if x]
        print(f"  not present in every view; present in {have}\n")
        verdict.append((rel, None)); continue
    drift = changed(b339, b350, text_of)
    print(f"  base drift 339 -> 350: {len(drift)} declarations"
          + ("  (bases agree; comparison exact)" if not drift
             else "  <- comparison for this file is NOT exact: " + ", ".join(sorted(nm(k) for k in drift)[:5])))
    A, B = changed(b339, v367, text_of), changed(b350, v374, text_of)
    Ai, Bi = changed(b339, v367, iface_of), changed(b350, v374, iface_of)
    Am, Bm = changed(b339, v367, iface_minus), changed(b350, v374, iface_minus)
    print(f"  L367 changed: {len(A):3d} declarations, {len(Ai):3d} interfaces")
    print(f"  L374 changed: {len(B):3d} declarations, {len(Bi):3d} interfaces")
    bt, bi, bm = A & B, Ai & Bi, Am & Bm
    print(f"  same declaration touched by BOTH : {len(bt)}" + ("" if not bt else "  " + ", ".join(sorted(nm(k) for k in bt)[:8])))
    print(f"  same interface changed by BOTH   : {len(bi)} (arm I)   {len(bm)} (arm I-minus)")
    print(f"  --> arm S/I verdict for this file: {'CONFLICT' if bt else 'NO CONFLICT'}")
    print()
    verdict.append((rel, bool(bt)))

print("=== done-when ===")
known = [v for _, v in verdict if v is not None]
print(f"  today: 3 file conflicts")
print(f"  arm I: {sum(1 for v in known if v)} file conflicts over the {len(known)} files measured")
for rel, v in verdict:
    print(f"    {'conflict ' if v else ('no conflict' if v is False else 'unmeasured')}  {rel}")
