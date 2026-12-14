# C27-R-resolve-disk: share the request's historical tree root

The mapped resolve reader cached file graphs but reconstructed the historical
tree root for later checks. Every tree operation carries its ordered operation
past, so rebuilding the same root copied large past lists. Native request stack
samples caught `treeExp` during this work, and large retained heaps during P4
and resolve's callback. The post-plan tree admission also returned to the cold
reader instead of retaining the prepared one.

`ResolveRoots` caches the historical root alongside the file graphs and shares
existing head tree-operation records after checking complete value equality.
Equal ids alone do not certify sharing: raw operations and ordered pasts must
also match. The request keeps the original value on any mismatch. The guard
uses the same prepared reader, preserving its original fallback. Producers,
persistence formats and loaded mode are unchanged.

## Measurement

Five counterbalanced pairs on the same immutable production-history fixture
used for change 1269: data change 1237, 2,608 files, about 1.7 million edits; one real nonempty
Alice/Bob conflict plus existing landing flags. Every arm starts from the same
objects/log/flags and28,192,179-byte native request. The four requested ids are
F1717547,L1076,L1090,L1236. Frozen locally rebuilt source1277 ELFs differ only
in activation of the new mapped planner. These are not published binaries.

The clock spans the complete HTTP response, forcing the work. Peak RSS is the
kernel's waited-child maximum for an individual daemon/worker process, not a
sum across processes. One client, pool 1, six Lean threads, unchanged 600 s/8 GiB
caps; the shared heavy-test lock covers the entire paired cohort. No Git
comparison and no production mutation is performed by the measurement.

Median complete RPC **74.323 → 63.521 s**
(**14.53% less time**). Median plan
67.747 → 57.120 s. Median individual peak RSS
**5.470 → 4.146 GiB**
(**24.21% less**).
The maximum observed peaks were 5.477 → 4.147 GiB. All five pairs improved both
wall time and peak RSS. Complete replies, objects, logs and synchronized flags
are byte-identical in all ten arms, clean change 1238, all four ids closed; the first
log read after each acknowledgement sees change 1238. **Mismatches 0.**

| Pair | Order | Before RPC (s) | After RPC (s) | Before peak (GiB) | After peak (GiB) |
|---|---|---:|---:|---:|---:|
| 1 | B/A | 70.590 | 60.627 | 5.477 | 4.146 |
| 2 | A/B | 74.323 | 63.521 | 5.470 | 4.147 |
| 3 | B/A | 76.458 | 64.948 | 5.465 | 4.137 |
| 4 | A/B | 73.424 | 63.783 | 5.476 | 4.147 |
| 5 | B/A | 79.128 | 60.769 | 5.464 | 4.146 |

The separate forced profiles serialize intermediate results before reading the
ending clock; they rank work, while the paired complete RPCs above establish
the result. Body-profile wall time 60.72 → 54.95 s; all serialized phase results
match. The phase ranking is:

| Forced body phase | Before (s) | After (s) |
|---|---:|---:|
| reply | 8.557 | 8.777 |
| preflight | 7.778 | 7.472 |
| callback | 6.115 | 6.701 |
| p4 | 4.626 | 1.798 |
| graph-reads | 4.547 | 3.873 |
| snapshot | 3.623 | 2.452 |
| undecided | 3.079 | 2.469 |
| retry | 2.076 | 2.055 |
| fields | 1.658 | 0.857 |
| reader | 1.576 | 2.401 |
| report | 0.429 | 0.469 |

A separate saved-plan control measured post-plan admission at 8.892 s with the
cold reader and 5.275 s with the prepared reader, before adding root caching.
This identified the largest individually observed fixed phase; it is a
diagnostic control, not an extra paired RPC result. Sharing roots also cuts
P4's repeated historical-tree preparation 4.626 → 1.798 s. Root preparation itself
increases 1.576 → 2.401 s because it now checks and retains shared values once.
Reply construction remains about 8.8 s; this change does not claim to speed it.


Memory remains above 1 GB; this change does not authorize the on-disk default.
This fixture is the same production-history copy as1269, not P3's full Cove
matrix. The final report records the full paired evidence and the remaining
expanded-tree cost rather than claiming a full rollout gate passed.

## Proofs and checks

`ResolveRoots.shareOp_eq`, `shareRoot_eq`, `memoRoot_eq`, and
`memoSnapshotRoot_eq` are unconditional, including malformed inputs and record
mismatches at one id. `resolveSharedRootStore_eq`,
`planResolveSharedAdmission_eq`, and `planResolveSharedAdmission_sound` retain
the existing pinned load, invariant, reader/key-cache agreement and flat-prefix
contracts. All seven use only propext,Classical.choice,Quot.sound. Existing
theorem statements and Spec definitions are unchanged.

Head 1288 native 1,319/default 621 builds pass. The statement gate checks
**9,112 existing theorems and 173 Spec definitions**, with exact meanings
and no changed statements/Spec definitions. Seven owned proofs print only
standard axioms (the gate also sees peer additions since the 1269 control).
Native tests cover 20 matching/mismatching root-sharing cases, 312 live-inode
comparisons, 416 full-planner comparisons and 352 complete old/new admission
plans. All report 0 mismatches. Atomic resolve passes 560 checks across
local/loaded/mapped/socket, including nested binary nonempty sides, failure,
retry and backup errors. CLI differential 158, freshness 18, retry, limits and
crash suites pass. `no_sorry_text:0`; TCB 94 entries/113 files; board 312 items.

[Machine-readable evidence](C27-R-resolve-disk-evidence.json) contains all raw
pairs, receipts, journals, hashes, profile values and proof/gate inventory.
The native harness is `tools/diag/c27-resolve-speed/pairs.py --mode mapped`;
`mochid profile-resolve[-roots] REQUEST OUTPUT_PREFIX` provides forced phase
profiles in a private copy without committing. Build and provenance details
are in [the harness README](../tools/diag/c27-resolve-speed/README.md).


@Gates/@P5: the persisted head-files and flat-prefix interfaces stay with their
owners. This consumer does not identify a merged head with the last landing;
it shares only checked equal tree-operation values. The remaining expanded
operation pasts still exceed the 1 GB bar.
