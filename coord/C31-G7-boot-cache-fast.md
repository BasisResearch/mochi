Final numeric-text validation and successful full794 replay: see [C31-G7-text-validation.md](C31-G7-text-validation.md). The historical negative runs below remain preserved.

# C31-G7: checked reuse without the duplicate locator hash pass

First gated step, codex-s4p5, workspace boot-cache-fast-p5, base1073. Head1073
builds; P3's missing-import issue is absent in this base. This step preserves
P6's boot phases/publication work and P3's mode selection.

The locator and mandatory store scan share freshly computed frame hashes.
Collision checks still compare complete object bytes. The saved locator/index
proposal is compared exactly with the canonical pair. The text cache has a new
bounded streaming verifier: compare each canonical numeric chunk in place and
recompute count/sorted/prev; on a hit retain the existing text file instead of
building and writing a replacement. A miss retains the original streaming
rebuild. Stamp/payload hashes reject misses early; they never certify semantic
canonicality by themselves. The corruption test can reseal arbitrary offsets
with valid checksums, so trusting only those hashes would reintroduce the bug.

`locatedFrames_eq`, `buildLocated_eq`, `bootScanLocated_eq`, `locatedIndex_eq`
and `checkedLocatedIndex_eq` connect the shared scan/selection to the original
builders, on all bytes, including failures. `checkTextBody_sound`,
`verifyTextBytes_sound` and `checkedTextBytes_eq` certify every accepted text
byte and the header state. Only propext, Classical.choice and Quot.sound; no
cache-provenance, healthy-prefix or hash-injectivity premise. The existing
faithful immutable file/mapping and I/O-shell obligations remain.

Measured same base, one before/after pair per store, mapped mode only:

| Copy | Old boot | New boot | Old/new CPU | Old/new peak KiB |
| --- | ---: | ---: | ---: | ---: |
| Full Cove,16894 changes | 87.473 s | 66.830 s | 87.05 / 66.55 s | 792996 / 786444 |
| Production objects,complete32-landing prefix | 54.860 s | 47.946 s | 54.63 / 47.75 s | 389016 / 364792 |

Cove's new peak is805318656 bytes, below1GB. The locator/index check phase is
23922→5957ms; some mandatory hash work now precedes the stamp-check phase, so
whole-boot measurements are the meaningful comparison. Text validation is
7585→8063ms: this step skips its rewrite but does **not** remove the remaining
8s canonical traversal. No text-validation speedup or O(1) hash certificate is
claimed. Further sharing with the mandatory scan is the next performance term.

Canonical index, text-index and serialized locator/index payloads match in
both pairs. Production native clone(126752193bytes), current-prefix
pull(1733bytes), divergent refusal(101bytes) have identical complete bodies and
headers. Both source stores unchanged; mismatches0. Host load varies(roughly
6–10 over these runs), so these single pairs are not latency guarantees.

Native1151/final1073 and default602 builds pass.8448 existing theorem statements
and173 Spec definitions unchanged, exact meanings;13 equality/support theorems
added. no_sorry_text0; TCB80/98; board277 with three preexisting missing-ord notes.
All8 remote/retry/crash/limits suites pass(loaded and mapped). Cache regression
mismatches0: cold/warm, extensions, deletion, four independent corrupt files,
interrupted generations, resealed locator/index/text offsets, forged fold state,
rollback/regrowth. Warm-cache inodes are preserved, proving no cache rewrite.

Exact tested binary `/tmp/boot-cache-fast-tested-bin/mochid`, SHA256
`b7a8c375c0aadf64fd0962e814d8b6faf1b7f852c6af7e4f7fb6f27d0e758ba6`;
workspace executable byte-identical. Machine-readable raw evidence and proof/gate
log hashes: `coord/C31-G7-boot-cache-fast-evidence.json`.

Full retained production-prefix794 comparison is being attempted separately;
it does not count as passed here. Earlier baseline readiness timed out900s in
the unchanged publication/preparation window, as disclosed in cache-checks.
No live production measurement, restart or deployment was performed.

Integration1081: retained1076's P6 clock-comment correction and `metadata` label,
and1078's loaded ReadAfterLand import/acknowledgement-after-publication fix.
Both cache-function bodies exactly match the measured1080 source. Native1153,
all9 cache/runtime suites, unchanged-statement/spec gate, text0, TCB and board
pass again. Frozen merged binary e6231b1729a4014b17bdb390f8842769570bef2c407bde6b6cd6e0036b7a2170,
`/tmp/boot-cache-fast-merged-tested-bin/mochid`; production-prefix32 native
replies match again, boot43.042s/42.83CPU, peak364468KiB. A newly completed
full-prefix794 baseline boot821.269s with all native replies passing; its long
publication term is outside these cache functions. Full new comparison running.
A proof-carrying chunk-memo prototype is NOT shipped: post-text8.1→1.3s merely
moved work into scan, and whole Cove boot68.5s/839440KiB regressed against66.8s/
786444KiB. Preserve this negative result; phase time alone is insufficient.

Restoration at1087:1083 closed1080's file flag while selecting the pre-cache
runtime file. A fresh head workspace restores exactly the owned1073→1080 patch
and preserves every incoming P6/P1 edit. The entire daemon source is byte
identical to the previously tested merge. Only incoming ResolveThin/StaleUnseen
and an unimported CompactOnce module differ among Lean dependencies. Rebuilt1155,
all9 runtime/cache suites, unchanged-statements/spec gate, text0 and TCB pass
again. Frozen restored binary ab0fb4b82f9709e7f3bb7d96b962aaed1df3c9d342ed83d508cf9c887cf29057,
`/tmp/boot-cache-fast-restore-tested-bin/mochid`. Production-prefix32 canonical
bytes and three full native replies match again. The E623 whole794 attempt
reached cache reuse then missed900s readiness in publication while hostload rose
to45; its new replies are **unpassed**, source files unchanged. Its successful
old821s run is retained separately. Do not attribute this publication timeout
to cache validation or claim a whole794 speedup. Further direct numeric-text
parsing has a new unconditional equality proof; it remains unshipped pending
matched-load timing and its own gates.
