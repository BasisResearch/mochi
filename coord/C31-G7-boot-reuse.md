> Safety correction after 1014: hashes and framing did not discharge semantic
> cache canonicality. `boot-checked-p5` now validates every proposed locator/index
> pair against the original full builder, and every proposed text table against
> the original streaming builder before use. The old timing below describes the
> unchecked 1014 path, not this correction. Warm validation repeats those two
> expensive phases; the final cost and new evidence are appended below.

# C31-G7: reuse the remaining mapped boot indexes

Taken over by codex-s4p5 from the C31-G7 handoff at lead's request, from head
979. The writer-table cache remains in place. The mapped boot now also retains
its canonical locator/change-index pair and numeric text index across restarts,
and extends both over appended changes. Larger text tails use the original
streaming builder (over 4096 changes or 100,000 new text rows).

`Mochi.Disk.locsIxMemo_eq` proves the entire locator/index pair equals `locsIx`,
including order and duplicate behavior. It uses `objLocs_append` and the existing
resolved-index extension proof. `Mochi.Disk.textIndexMemo_eq` combines
`checkedTextSpans_prefix`, `textSpanRows_reuse`, and `appendTextRows_eq` to prove
the exact full text-index encoding is produced. Old text rows stay as numeric
bytes, without decoding the old rows into a list. Codec round trips for both
stamps and the locator payload are also proved. All reported axioms are the
standard `propext`, `Classical.choice`, and `Quot.sound`.

Assumptions remain explicit: a healthy committed prefix (valid frames, resolved
records), canonical data previously written by this daemon, exact covered
object/log prefixes, and for text rows the same covered index entries and an
appended store order. The existing trusted boot shell binds these identities
using lengths and hashes. This is not a proof that finite hashes cannot collide.
The cache is auxiliary, its metadata is checksum-framed, and data is published
before its stamp under the existing store lock. Missing, damaged, truncated,
stale, or partly published caches rebuild. The existing `RdTables.Written` and
`TextIndexWritten` reader certificates are unchanged.

Mode boundary: the inherited 21-second locator and 8-second text phases are
mapped-mode Cove measurements. This change preserves the existing daemon mode
selector. Checked-in service configuration defaults to loaded mode unless
separately overridden, so mapped timings must not be presented as evidence for
a 31-second loaded production boot.

Reproduce with `tools/diag/c31-boot-reuse/run.py BINARY SEED OUT --aux AUX`.
The Cove boot probes use normal child mode, a fixed pool of two and six Lean
threads. The production-prefix reply probes add `--pulls --in-process` to both
binaries: full clone, current-prefix pull, and divergent-prefix refusal. Their
complete response headers and bytes are compared, with successful store replies
also decoded and checked against the seed. The old binary's forked full clone
and forge reads hit the existing 30-second soft deadline on this prefix; the
in-process comparison isolates reply values from that transport limit. The
normal child mode and caps remain covered by both-mode runtime suites. No live
mode or cap is changed. Own mapped probes run sequentially; they do not run the
10 GB footcheck or occupy its shared lock.
Each run uses private reflink copies, pins a single binary and mode, records
boot phases and parent RSS/HWM, compares store hashes before/after, and saves
complete response bytes. Performance runs are made after this task's builds
and other CPU-heavy gates finish. Cold runs only establish caches; their timings are excluded.

Validation: native build 1,112 jobs; default build 525 jobs; statement gate
8,235 existing theorems and 173 spec definitions unchanged, with exact meanings;
`no_sorry_text` 0; TCB 74 entries / 92 files. The remote, retry, daemon-crash,
and limits suites pass in both loaded and mapped modes. Board validation passes
with its two pre-existing missing-order notes.

The enhanced `tools/foot_reuse_test.sh` checks its forge regression query set, unchanged
restart, two appended snapshots, canonical locator/index and text-index bytes,
missing caches, corruption of each of the four cache data/stamp files, mixed
publication generations, a rewound shorter store, and regrowth. Result:
`footprint reuse: mismatches 0`. Its tiny fixture uses the same one-second read
soft timer and pool of two for every boot, avoiding unrelated waits on the
mapped handler's existing blocking deadline tasks.

The final artifact also omits the redundant parse of the covered old log. The
stamp already binds that healthy prefix; only appended log records need parsing.
This reduces transient boxed-list allocation without changing the cache
extension function or its equality theorem. `prefixFold_eq` and
`logHashPrefix_eq` also preserve the exact old prefix hash while folding in
place, eliminating the temporary copy of the covered object file. The helper
is inline so the compiler specializes the concrete UInt64 hash loop.

Results are in [the evidence JSON](C31-G7-boot-reuse-evidence.json). Warm means
the persisted caches exist; the first boot creates the additional caches.
Copy setup, preflight hashes and response comparisons are excluded from boot time.

| Copy and sampling | Old warm boot | New warm boot | Old / new boot peak |
| --- | ---: | ---: | ---: |
| Cove, median of two each, BAAB order | 81.1 s | 55.5 s | 855 / 853 MiB |
| Production prefix 794, one before/after pair | 205.5 s | 192.4 s | 1,726 / 1,781 MiB |

The production data is a retained immutable prefix of the real store, not the
current live head or a measurement of its reported 31-second boot. Its
`headIs=none` metadata construction still dominates startup. Both versions of
that copy exceed 1 GB; Cove stays below 1 GB, including the measured boot peak.
Shared-machine timings vary; the JSON retains every phase and sample rather
than implying uniform production latency.

Byte comparisons: **mismatches 0** for both complete canonical table files on
all six runs, all three production-copy response headers/bodies, and the
unchanged authoritative objects/log files. Clone replies contain 126,794,009
bytes; current-prefix replies 43,549; divergent-prefix replies 101. All three
are HTTP 200; the last is the expected typed refusal. Successful store replies
are independently decoded and checked against the seed's complete bytes.

Exact native candidate used in the final comparison:
`/tmp/boot-reuse-ship-bin/mochid`, SHA-256
`10cdf208eb634c21f145cd6fee99c35daac3ba88c7beccc78799e93aa960c3c9`.
The old candidate is the frozen head-979 build, SHA-256
`c9b1874f82e825ad06f51fb16ca99075cf25281e07516c89494ae2c42557f61b`.
The server is deployed by lead from the landed source, not from this Nix-linked
local executable.

After refreshing to base 1006, the three new proof files and all eight cache/hash
functions remain byte-identical to the measured candidate. The queued P6
`IxGrow` handoff and concurrent `BootTreeCache`, `BootRowsOnce` and mapped status
changes are preserved. Merged native build: 1,128 jobs; default: 527. The full
reuse fixture and all four runtime suites pass again in both modes. The merged
statement gate preserves all 8,260 existing theorems (including these new cache
proofs) and all 173 specs. Text check: 0; updated shared TCB manifest: 77/95;
board: 262 items with the same two existing order notes. The additional shared
TCB entries are the concurrent Mread fill modules, not this cache change.
