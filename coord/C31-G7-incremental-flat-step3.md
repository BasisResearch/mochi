# Checked candidate/rank reuse during historical replay

Wiring correction (C31-G7-replay-entry): the daemon binaries measured
below still called the class-cache replay. The later chained substitutions
did not reach the rank/chain replay at these entry points. The pure equality
proofs, explicit native differential tests and raw mismatch-free copy results
remain valid; the small timing differences cannot be attributed to rank or
chain reuse. The direct entry-point fix is tracked separately.

`LinesRankCache.lean` carries the candidate walk and its ranking/vertex result
when the complete persistent order state, vertex set and edge list are equal.
Deletes can change liveness while leaving these inputs unchanged. Hits use
exact shared-structure equality, misses use the existing batch computation;
no rank hash map is retained. `cleanCachedRanks_eq` identifies the Boolean
and both existing cache outputs with `cleanCached2`. The new rank memo's
invariant is internal and independent of the operation environment.

`BootFlatRanks.lean` carries the invariant from empty replay and projects back
to the complete old `FlatClasses` result. `bootRanksStep_eq`,
`bootRanksLinear_eq` and `loadRowsRanksB_eq` preserve the complete byte loader,
including both ancestor modes and all errors on arbitrary bytes. Only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) occur. Existing statements
and specs are unchanged. The compiler substitution precedes the existing boot
seed; its theorem is unchanged. Graph/order maps are projected before updates
to preserve unique ownership rather than copying retained hash tables.

Frozen candidate `/tmp/flat-incremental-ranks-bin/mochid`, SHA256
`9d0c0f45be7f37433f42f4929a22d5026f9a49b546209543e6dd7a0e328f71d9`.
Control is published1234's binary, SHA256
`7133fb03f10665de3f7fba7ab86cd3a6ad809fbba436f26543a685ec14a62bab`.
Both arms measure loaded certifying replay, six serial fresh copies under both
fleet memory locks. This is not a mapped-memory or sub1GB measurement.

| Measurement | Control | Candidate |
| --- | ---: | ---: |
| Cove16,894, first-use flags | 123.292 s | 115.965 s |
| Cove, complete conflicts request | 133.383 s | 125.607 s |
| Production1,151, certifying boot ABBA median | 41.261 s | 38.498 s |
| Cove peak | 9,684,880 KiB | 9,680,596 KiB |
| Production maximum peak of two runs | 5,791,720 KiB | 5,787,244 KiB |

The improvement is modest. Shared-machine variation limits precision:
production controls are35.314/47.207s, candidates35.922/41.074s. Cove is one
pair. The production fixture is the previously pulled complete actual1151
history (including headIs=none), not a current1250 production snapshot. Every
complete body and header list, every saved flags file, and all object/log
hashes match within each store group: mismatches0. No live store/process changed.

Native build1258/default pass, full elaborated gate protects8974 prior
statements and173 specs with exact unchanged meanings, no_sorry_text0, TCB
91entries/110files unchanged. All11 loaded/mapped runtime suites pass; shell
fixtures privately isolate only root/port, original assertions/files unchanged.
Native differential26255 cases mismatches0, including missing/rewritten IDs,
malformed schedules and rejected graph proposals.

Overall task remains active: fresh topology still needs batch ranking, and
chain checks remain batch. At the lead's updated split, Gates owns persistence
of buildFlatTab's main.back?-keyed output; P5 is implementing its complete
incremental advancement. Board1248 records the proposed shared certificate and
shape and retires P5's unlanded duplicate persistence prototype.

Machine-readable evidence: `coord/C31-G7-incremental-flat-step3-evidence.json`.
