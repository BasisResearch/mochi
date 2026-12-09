# Compressing Mochi's cold history with lean-zip (C28)

Board item C28: compress the append-only history (`.mochi/objects`, `.mochi/log`) with a
verified DEFLATE codec, tuned for Mochi and Cove history and measured against git
packfiles. This document covers the codec, the layouts measured and the numbers. Wiring
compression into the store waits for mochid2's cold log format (C27); nothing here
changes how Mochi stores history today.

## The codec

`vendor/lean-zip` (Kim Morrison's lean-zip, Apache-2.0) at upstream `2f7a63f`, with its
dependency `vendor/lean-zip-common`; `vendor/README.md` says what was vendored and changed.
In short:

- It builds on Mochi's Lean (v4.34.1) without source changes.
- Upstream's proofs used `bv_decide` 94 times; those rest on compiled evaluation (axioms
  `_native.bv_decide.ax_*`), which Mochi does not admit (C28-D2). Every one is re-proved in
  the kernel. `#print axioms` of the round-trip theorem

  ```lean
  theorem Zip.Native.zlib_decompressSingle_compress (data : ByteArray) (level : UInt8)
      (maxOutputSize : Nat) (hsize : data.size ≤ maxOutputSize) :
      ZlibDecode.decompressSingle (ZlibEncode.compress data level) maxOutputSize = .ok data
  ```

  and of `ZlibEncode.compress` and `ZlibDecode.decompressSingle` gives only `propext`,
  `Classical.choice`, `Quot.sound`. All 2,418 upstream theorems keep exactly their
  statements and all 1,576 definitions their bodies (compared by expression hash).
- Trusted beyond the proofs (`docs/TCB.md`, "lean-zip"): byte-array primitives in C, and
  three `@[implemented_by]` substitutions on the encoder's side only. So a writer must
  decompress what it compressed, with the proved decoder, and compare before keeping it
  (C28-R1); then the encoder's gaps can cost compression but never data.
- No preset dictionaries: the encoder always writes FDICT=0 (`compress_no_fdict`) and the
  decoder rejects FDICT. Whether to add them is decided by measurement (C28-D3).

## What history looks like

`histdump OBJECTS DIR` (`spec/HistDump.lean`) reads a store's objects (frames of compact
change objects, `Fast.cobjC`) and writes the same content regrouped: the change objects in
store order (`order.bin`), the line texts grouped by the file they were inserted into, each
file's history together (`byfile.bin`, `files.tsv`), and the change objects without their
texts (`rest.bin`).

| history | objects | changes | line texts | files | texts | structure without texts |
|---|---|---|---|---|---|---|
| Mochi (2026-12-09) | 12.7 MB | 185 | 154,367 | 586 | 9.0 MB | 3.2 MB |
| Cove (git import, from `/root/c27/cove`) | 290.4 MB | 16,894 | 2,293,393 | 1,783 | 197.2 MB | 84.8 MB |

## Layouts

Every layout is a list of segments, each compressed alone so that it can be read alone:

- **order**: the change objects in store order, cut into segments of whole objects;
- **file**: each file's line texts together, whole files packed into segments of at most
  1 MB, then the change objects without their texts (`rest.bin`) in 1 MB segments. So a
  file's history usually sits inside DEFLATE's 32 KB window, next to its own earlier
  versions. Reading one file means decompressing one segment.

Grouping is undone exactly: `Mochi.Cold.ungroup_group` (`spec/Mochi/Cold/Group.lean`,
brute-forced first by `tools/cold_group_check.py`) rebuilds the store-order records from
the key sequence and the per-file buckets. A segment reads back exactly the records
written into it at every level: `Mochi.Cold.readSeg_writeSeg`
(`vendor/zipbench/ZipBench/Segment.lean`), from lean-zip's round-trip theorem and Mochi's
codec round trip, with `writeSegChecked` as the writer's check (C28-R1). All rest only on
the standard axioms.

## Numbers (the box, 2026-12-09)

### Git, the baseline

Mochi has no git history of its own, so its git baseline is built: one commit per Mochi
change (188 commits, each the tree of `mochi workspace new --base N`). Cove's is its git
mirror (`/srv/mirrors/cove`, 19,062 commits; Mochi's import holds the 16,894 first-parent
ones, so git has somewhat more history here). Packs made with `git repack -adf`; "read all"
is `git cat-file --batch-all-objects --batch` (every object, deltas resolved), warm cache.

| history | repack | pack | repack time | read all |
|---|---|---|---|---|
| Mochi | default | 3.81 MB | 0.08 s | 0.04 s |
| Mochi | aggressive (window, depth 250) | 3.77 MB | 2.1 s | 0.04 s |
| Cove | default | 60.9 MB | 6.8 s | 6.2 s |
| Cove | aggressive | 58.0 MB | 9.2 s | 12.8 s |

### System zlib, every layout (`tools/history_layouts.py`)

Compressed size in MB (Mochi 12.7 MB raw, Cove 290 MB raw):

| layout | Mochi L1 | L6 | L9 | Cove L1 | L6 | L9 |
|---|---|---|---|---|---|---|
| whole (one stream, a bound) | 5.34 | 4.96 | 4.95 | 74.58 | 70.60 | 70.41 |
| order, 64 KB segments | 5.41 | 5.06 | 5.06 | 75.30 | 71.48 | 71.31 |
| order, 1 MB segments | 5.34 | 4.96 | 4.95 | 74.63 | 70.66 | 70.47 |
| file, one segment per file | 4.75 | 4.43 | 4.42 | 66.20 | 62.09 | 61.69 |
| **file, 1 MB segments** | 4.63 | **4.21** | 4.20 | 65.92 | **61.65** | 61.25 |
| file, 1 MB, 32 KB preset dictionary | 4.66 | 4.24 | 4.23 | 66.21 | 61.98 | 61.58 |

Reading everything back with zlib takes 0.02 s for Mochi and 0.35 s for Cove.

### lean-zip, the verified codec (`vendor/zipbench`)

`zipbench DUMP` writes 1 MB segments with `writeSeg` (lean-zip's `ZlibEncode.compress`),
checks each with the proved decoder as the writer would (C28-R1), then reads everything
back with `readSeg` (decompress, then decode the records). Sizes include 8 bytes of
header per segment. "Check" is decompression alone; "read all" adds decoding the records
with Mochi's list-based codec, which is most of it.

| history | layout | level | size | compress | check (decompress) | read all | check failures |
|---|---|---|---|---|---|---|---|
| Mochi | order | 1 | 5.74 MB | 122 MB/s | 0.10 s | 0.31 s | 0 |
| Mochi | file | 1 | 4.87 MB | 126 MB/s | 0.09 s | 0.33 s | 0 |
| Mochi | order | 6 | 4.91 MB | 32 MB/s | 0.13 s | 0.32 s | 0 |
| Mochi | **file** | **6** | **4.21 MB** | 38 MB/s | 0.10 s | 0.30 s | 0 |
| Mochi | order | 9 | 4.87 MB | 4.9 MB/s | 0.15 s | 0.37 s | 0 |
| Mochi | file | 9 | 4.16 MB | 4.9 MB/s | 0.12 s | 0.32 s | 0 |
| Cove | order | 1 | 83.24 MB | 159 MB/s | 1.79 s | 5.87 s | 0 |
| Cove | file | 1 | 71.41 MB | 158 MB/s | 1.75 s | 5.93 s | 0 |
| Cove | order | 6 | 69.90 MB | 43 MB/s | 2.57 s | 6.80 s | 0 |
| Cove | **file** | **6** | **60.79 MB** | 49 MB/s | 2.19 s | 6.39 s | 0 |
| Cove | order | 9 | 65.24 MB | 4.6 MB/s | 2.58 s | 7.02 s | 0 |
| Cove | **file** | **9** | **56.00 MB** | 4.6 MB/s | 2.27 s | 6.61 s | 0 |

## Findings

1. **Group by file.** It shrinks history by 15% on Mochi and 13% on Cove at level 6, at
   no cost in speed. Segment size hardly matters once files are grouped (one per file vs
   1 MB: 1–5%); 1 MB keeps the segment count small.
2. **Level 6 when writing; level 9 is worth it for history that has gone cold.** With
   zlib, level 9 gains under 1%. lean-zip's level 9 searches harder (lazy matching over
   longer chains): on Cove it is 8% smaller than its level 6 (56.0 against 60.8 MB),
   smaller than zlib at any level and smaller than git's aggressive pack. But it runs at
   about 5 MB/s, about 60 s for Cove's 282 MB, against 49 MB/s at level 6. Level 1 is
   7–17% larger. So: level 6 where a writer waits, level 9 for a background
   recompression of segments that no longer change (board C28-D4).
3. **No preset dictionaries.** A 32 KB dictionary of the most frequent lines makes things
   slightly worse (0.5–0.7%): grouping already puts each line next to its earlier
   versions, which is what a dictionary would supply. That is far below the 10% that
   C28-D3 set for adding FDICT support, so lean-zip stays without it.
4. **Against git.** Grouped by file, Cove's history is 60.8 MB at level 6 and 56.0 MB at
   level 9 with lean-zip, against git's 60.9 MB (default) and 58.0 MB (aggressive), and
   git's mirror holds about 13% more commits. For Mochi git is smaller (3.8 MB against
   4.2 MB): Mochi's change objects carry line identities and dependencies, which git does
   not record at all. Reading everything: system zlib takes 0.35 s for Cove, lean-zip's
   proved decoder 2.2 s, and git 6–13 s (deltas resolved).
5. **lean-zip's sizes match or beat zlib's.** At level 6 they are within 1.5%, and
   lean-zip is smaller on Cove; level 1 is up to 8% larger. lean-zip compresses at
   38–49 MB/s at level 6. Its proved decoder reads about 125 MB/s, so reading one file's
   1 MB segment takes about 8 ms. Decoding records with Mochi's list-based codec then
   costs twice that (4 s of Cove's 6.4 s). The cold log format (C27) should decode from
   `ByteArray` directly. The writer's check (one decompression) costs about a third of
   compression time at level 6 and never failed (894 segment writes: both histories, both layouts, three levels).
