#!/usr/bin/env python3
"""C28: how well does a Mochi store's history compress under each layout? (system zlib)

  tools/history_layouts.py DUMP [LEVELS]

DUMP is a directory written by `histdump OBJECTS DUMP` (spec/HistDump.lean): order.bin
(the change objects in store order), byfile.bin + files.tsv (line texts grouped by file,
each file's history together) and rest.bin (the change objects without their texts).
This is a quick estimate with the system zlib, to choose which layouts to run through
lean-zip (tools/zipbench, the verified codec); docs/history-compression.md has both.

Layouts (each a list of independently compressed segments, so any one can be read alone):
  whole        the objects as one stream (no random access; a bound)
  order-64K    store order, 64 KB segments
  order-1M     store order, 1 MB segments
  file         one segment per file's history, plus rest.bin in 1 MB segments
  file-1M      whole files packed into segments of up to 1 MB, plus rest in 1 MB segments
  file-1M-dict file-1M, each segment compressed with a 32 KB preset dictionary of the
               corpus's most frequent lines (the dictionary stored once, counted)
For each: compressed bytes, ratio, compress MB/s, and time to decompress everything.
"""
import sys, time, zlib, collections

def segs_fixed(b, n):
    return [b[i:i + n] for i in range(0, len(b), n)] or [b''] if b else []

def files(dump):
    by = open(f'{dump}/byfile.bin', 'rb').read()
    out = []
    for l in open(f'{dump}/files.tsv').read().splitlines()[1:]:
        k, off, n, _ = l.split('\t')
        out.append(by[int(off):int(off) + int(n)])
    return out

def pack(chunks, cap):
    """Whole chunks into segments of at most cap bytes (a chunk bigger than cap is alone)."""
    out, cur = [], bytearray()
    for c in chunks:
        if cur and len(cur) + len(c) > cap:
            out.append(bytes(cur)); cur = bytearray()
        cur += c
    if cur: out.append(bytes(cur))
    return out

def dictionary(chunks, size=32768):
    cnt = collections.Counter(l for c in chunks for l in c.split(b'\n') if len(l) > 3)
    d = bytearray()
    # most frequent last: DEFLATE reaches nearer bytes with shorter distances
    for l, _ in reversed(cnt.most_common(4000)):
        if len(d) + len(l) + 1 > size: continue
        d += l + b'\n'
    return bytes(d[-size:])

def run(name, segs, level, zdict=None):
    raw = sum(len(s) for s in segs)
    t0 = time.perf_counter()
    comp = []
    for s in segs:
        c = zlib.compressobj(level, zlib.DEFLATED, 15, 9, zlib.Z_DEFAULT_STRATEGY, zdict) if zdict else zlib.compressobj(level)
        comp.append(c.compress(s) + c.flush())
    t1 = time.perf_counter()
    for c, s in zip(comp, segs):
        d = zlib.decompressobj(zdict=zdict) if zdict else zlib.decompressobj()
        assert d.decompress(c) + d.flush() == s
    t2 = time.perf_counter()
    size = sum(len(c) for c in comp) + (len(zdict) if zdict else 0)
    print(f'{name:14} L{level}  {len(segs):7} segs  {raw/1e6:9.2f} MB -> {size/1e6:8.2f} MB  '
          f'ratio {raw/size:5.2f}  compress {raw/1e6/(t1-t0):7.1f} MB/s  read all {t2-t1:6.2f} s', flush=True)
    return size

def main():
    dump = sys.argv[1]
    levels = [int(x) for x in (sys.argv[2] if len(sys.argv) > 2 else '1,6,9').split(',')]
    order = open(f'{dump}/order.bin', 'rb').read()
    rest = open(f'{dump}/rest.bin', 'rb').read()
    fs = files(dump)
    restsegs = segs_fixed(rest, 1 << 20)
    d = dictionary(fs)
    for lv in levels:
        run('whole', [order], lv)
        run('order-64K', segs_fixed(order, 1 << 16), lv)
        run('order-1M', segs_fixed(order, 1 << 20), lv)
        run('file', fs + restsegs, lv)
        run('file-1M', pack(fs, 1 << 20) + restsegs, lv)
        run('file-1M-dict', pack(fs, 1 << 20) + restsegs, lv, d)

if __name__ == '__main__':
    main()
