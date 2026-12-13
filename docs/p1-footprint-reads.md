# Mapped footprint read agreement (C27-S4-P1)

`Mochi.Disk.rdDisk_agrees` proves the original `Rd.Agrees` contract for
`rdDisk`: every scalar, object, text, head, writer-list and object-hash read
matches `Rd.ofState`. It assumes successful store loading, the existing
state invariant, a canonical `RdTables.Written` certificate for the mapped
files, and P2's specified op/ancestor/snapshot read equations.

`headFold_eq` supplies the general head replay proof; `headFast_eq` proves
the functional evaluator equals that replay. `hashSet_eq` covers every
stored object hash, including unsubmitted objects. `textRead_eq` uses a
checked monotone-text fast path with an exact last-writer fallback.
`prepareDiskAt_rdDisk` proves equality of the entire prepared reader, so
per-object text caches used by the exhaustive check preserve every read.
The reader retains mapped tables, small metadata and decoded-object cache
data; it does not capture a loaded FState. All compilation simplifications
have proved equality; there are no new axioms or unproved compiler overrides.

Build with at most six Lean threads, then run:

```
cd spec
env LEAN_NUM_THREADS=6 nice lake build footcheck_p1
.lake/build/bin/footcheck_p1 /Users/kirancodes/c27s4/cove /Users/kirancodes/c27s4/ws
```

The checker uses separate processes for preparation, table-only residency
and comparison against the loaded oracle. It checks every stored object's
contents and hash, every text, all head/writer keys from the union of both
inventories, and absent-key samples. The resident process sweeps objects,
texts, writers and hashes and must stay below 1,000,000,000 bytes; full
expanded heads are compared in the separate oracle process.

The optional `--query-memory COVE TABLES` diagnostic also materializes all
full heads in the resident process. It peaked at 1,249,580 kB on Cove and
fails the budget. Thus P1's field agreement and table-only residency do not
establish the split's end-to-end daemon/request memory target. Integration
must still reduce full line-head construction cost; the root-only profile
peaks at 789,940 kB. No impossibility claim is made about the present interface.

Final Cove validation: `mismatches 0` across 16,894 objects, 1,785 keys
(including absent), 2,293,393 text reads, 16,894 stored hashes and 1,000
absent hashes. Table-only resident peak: 708,528 kB. Separate loaded-oracle
comparison peak: 5,641,120 kB. Statement gate: 7,031 existing theorems and
173 spec definitions unchanged, meaning exact; standard axioms only.

Fresh-head validation on 677 (2026-12-13) also passes: `mismatches 0`,
with the same exhaustive counts, table-only peak 749,860 kB, separate oracle
peak 5,679,252 kB and elapsed 5m33.62s. The checker honors `TMPDIR` for its
prepared tables, so a full shared `/tmp` quota can be avoided with a private
temporary directory. L669 was already resolved by 673.

An equality-proved experiment removing the first-object cache still peaked
at 1,249,520 kB when expanding every head. It was rejected and left out of
the implementation; this result does not identify an interface limitation.

Precomputing writer line IDs before constructing the line graph has an
unconditional equality proof, but its native prototype peaked at
1,285,012 kB. This experiment was also rejected and is not part of the
reader. The measurements leave full line-head construction as followup
work for the daemon integration.

An allocator-only diagnostic using the installed jemalloc with zero dirty
and muzzy decay peaked at 1,250,172 kB (1m40.24s), still over budget.
No allocator or deployment change is included.

The finishing change was refreshed onto head 683. Its three reader proof
modules are byte-identical to the exhaustively checked head 677 sources.
The rebase passes the same 7,265-theorem/173-definition statement gate,
with exact meaning, plus the text and TCB checks.
