# C27-T-M2-R1 measurement only (no mochi format uses it): the spans of some reads, as offsets into
# the distinct-text file written by `mmapcheck textstats` (texts in first-seen
# order, each followed by a newline).  usage: blobspans.py MIRROR TEXTS OUTDIR [seen|head]
# (head: lay the texts out with each live file's head lines together, in TEXTS.head)
import struct, sys, os
mir, texts, outd = sys.argv[1:4]
os.makedirs(outd, exist_ok=True)
r = lambda n: open(f"{mir}/r/{n}", "rb").read()
obj = open(f"{mir}/objects", "rb").read()
T = {n: r(n) for n in ["files", "fpaths", "fl", "chg", "ed", "el", "big"]}
def cell(t, c): return struct.unpack_from("<Q", T[t], 16 + 8 * c)[0]
def rows(t, w): return struct.unpack_from("<Q", T[t], 8)[0] // w
def span(c):
    if c >> 62 & 1:
        k = c & ((1 << 62) - 1); o = cell("big", 2 * k); l = cell("big", 2 * k + 1) & ((1 << 63) - 1)
        return o, l
    return c & ((1 << 37) - 1), (c >> 37) & ((1 << 25) - 1)
blob = open(texts, "rb").read()
off = {}; i = 0
layout = sys.argv[4] if len(sys.argv) > 4 else "seen"
if layout == "seen":
    for t in blob.split(b"\n")[:-1]:
        off.setdefault(t, i); i += len(t) + 1

def to_blob(cells):
    out = []
    for c in cells:
        o, l = span(c); b = obj[o:o + l]
        out.append((off[b], l))
    return out
files = {}
for k in range(rows("files", 8)):
    po, pl = cell("files", 8 * k), cell("files", 8 * k + 1)
    files[T["fpaths"][po:po + pl].decode("utf-8", "replace")] = k
if layout == "head":  # each live file's head lines together (path order), then the rest as first seen
    parts = []
    def add(t):
        global i
        if t not in off: off[t] = i; parts.append(t); i += len(t) + 1
    for p in sorted(files):
        k = files[p]; ls, ln = cell("files", 8 * k + 4), cell("files", 8 * k + 5)
        for l in range(ls, ls + ln):
            o, n = span(cell("fl", l)); add(obj[o:o + n])
    for t in blob.split(b"\n")[:-1]: add(t)
    with open(texts + ".head", "wb") as f:
        for t in parts: f.write(t + b"\n")
    print(f"head layout: {i} bytes")
def file_cells(p):
    k = files[p]; ls, ln = cell("files", 8 * k + 4), cell("files", 8 * k + 5)
    return [cell("fl", l) for l in range(ls, ls + ln)]
def change_cells(i):
    for k in range(rows("chg", 5)):
        if cell("chg", 5 * k + 2) == i:
            e0, en = cell("chg", 5 * k + 3), cell("chg", 5 * k + 4); cs = []
            for e in range(e0, e0 + en):
                l0, nd, nn = cell("ed", 6 * e + 3), cell("ed", 6 * e + 4), cell("ed", 6 * e + 5)
                cs += [cell("el", l) for l in range(l0, l0 + nd + nn)]
            return cs
    raise KeyError(i)
# a typical source file: the .py file whose line count is closest to 1000
typ = min((p for p in files if p.endswith(".py")), key=lambda p: abs(cell("files", 8 * files[p] + 5) - 1000))
reads = {"show-font": file_cells("kitty_tests/iosevka-regular.ttf"), "show-change-15142": change_cells(15142),
         "show-change-16900": change_cells(16900), "show-typical": file_cells(typ)}
for name, cs in reads.items():
    sp = to_blob(cs)
    with open(f"{outd}/{name}.spans", "wb") as f:
        for o, l in sp: f.write(struct.pack("<QQ", o, l))
    print(f"{name}: {len(sp)} lines, {sum(l for _, l in sp)} bytes" + (f" ({typ})" if name == "show-typical" else ""))
