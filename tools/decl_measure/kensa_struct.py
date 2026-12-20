"""Does early cutoff have headroom on KENSA? The number that decides slices 4-6.

On Mochi (docs/decl-redesign.md section 18) it did not: arm I-minus equalled
arm I, no landing was proof-only, and none added a @[simp] lemma or instance.
The standing hypothesis was that a proof-heavy repository differs. Kensa is a
verified x86/ARM semantics, so this is the test.

Reads only the files the last 200 Kensa landings touched, fetched at head from
the forge's file-at endpoint. No store replay.
"""
import json, os, sys, statistics
sys.path.insert(0, os.path.dirname(__file__))
from leanparse import layer, sig_body, unfoldable, iface_lines, PROOF_KINDS

S = sys.argv[1]
D = os.path.join(S, "kensa-head")
files = [f for f in sorted(os.listdir(D)) if not f.startswith(".")]
print(f"{len(files)} Kensa .lean files, at head")

L = U = C = SIG = PB = DB = 0
per, zero = [], []
simp_decls = inst_decls = 0
attr_kinds = {}
for fn in files:
    try:
        j = json.load(open(os.path.join(D, fn)))
    except Exception:
        continue
    lines = [(int(r["id"]), r["text"].encode()) for r in j.get("lines", [])]
    if not lines:
        continue
    path = fn.replace("_", "/").split("/")
    units, ctx = layer(path, lines)
    raw = {i: t for i, t in lines}
    for _k, _o, d in units:
        d.code_lines = iface_lines(d, raw)
    per.append(len(units))
    if not units: zero.append(fn)
    L += len(lines); C += len(ctx)
    for _k, _o, d in units:
        U += len(d.ids)
        sig, body = sig_body(d)
        SIG += len(sig); nb = max(len(body) - 1, 0)
        if unfoldable(d.kind): DB += nb
        else: PB += nb
        if any("simp" in a for a in d.attrs): simp_decls += 1
        if d.kind == "instance" or any("instance" in a for a in d.attrs): inst_decls += 1
        for a in d.attrs:
            attr_kinds[a] = attr_kinds.get(a, 0) + 1

print(f"\n== structure ==")
print(f"  declarations per file: median {statistics.median(per):.0f}, mean {statistics.mean(per):.1f}, max {max(per)}")
print(f"  files with no declaration: {len(zero)}")
print(f"  lines {L}: in declarations {U} ({100*U/L:.0f}%), context {C} ({100*C/L:.0f}%)")
print(f"  of the {U} declaration lines:")
print(f"    signatures           {SIG:6d} ({100*SIG/U:.0f}%)")
print(f"    PROOF bodies         {PB:6d} ({100*PB/U:.0f}%)   <- early cutoff hides these")
print(f"    def/structure bodies {DB:6d} ({100*DB/U:.0f}%)")
print(f"  => share of ALL lines early cutoff hides: {100*PB/L:.0f}%")

tot_decls = sum(per)
print(f"\n== what D3 part 3 would act on ==")
print(f"  declarations carrying a simp attribute : {simp_decls} of {tot_decls} ({100*simp_decls/max(tot_decls,1):.1f}%)")
print(f"  instances                              : {inst_decls} of {tot_decls} ({100*inst_decls/max(tot_decls,1):.1f}%)")
if attr_kinds:
    print(f"  attributes seen:")
    for a, n in sorted(attr_kinds.items(), key=lambda kv: -kv[1])[:10]:
        print(f"    {n:5d}  {a}")
else:
    print(f"  attributes seen: NONE")
