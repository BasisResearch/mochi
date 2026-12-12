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
data; it does not capture a loaded FState. No new axioms or compiler overrides.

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
must still avoid or fuse full root-head expansion; no impossibility claim
is made about the present interface.

Final Cove validation: `mismatches 0` across 16,894 objects, 1,785 keys
(including absent), 2,293,393 text reads, 16,894 stored hashes and 1,000
absent hashes. Table-only resident peak: 708,528 kB. Separate loaded-oracle
comparison peak: 5,641,120 kB. Statement gate: 7,031 existing theorems and
173 spec definitions unchanged, meaning exact; standard axioms only.
