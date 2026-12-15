# SnapshotU flat-table reads through retry certification

Owner codex-s4p3, C27-S4-P0-U-table. Both staged optimizations are applied to fresh head1432; measured binaries below were built on1422. Loaded remains the default.

The live U profile found repeated historical file reconstruction in both untouched-file checks and final retry certification. `Foot/PatchFlatLand.lean` keeps existing flat-table reads for each unpatched file. `Foot/UFlatRetry.lean` uses the same table for the retry workspace and advances a valid partial table across the proposed landing. A runtime membership check retains a table only when its anchor occurs in the old main. All misses, patches, guards, fallbacks, outputs and action order keep the reference behavior.

There are23 kernel-checked equality/soundness proofs, including `PatchFlatLand.plan_eq`, `PatchFlatLand.plan_sound`, `UFlatRetry.retry_eq`, `UFlatRetry.advance_ok`, `UFlatRetry.plan_eq`, and `UFlatRetry.plan_sound`. They use only `propext`, `Classical.choice`, and `Quot.sound`. The complete planner retains the original `RelF2`, `InvSnap`, key-cache validity and `TabIFor` premises. Existing definitions and theorem statements are unchanged. The only existing source edit is two imports and the inner daemon planner call; the outer attempt memo and other agents' algorithms are preserved.

The serial Cove prefix ran42requests in each mode, using the same binary, original caps, six Lean threads, pool1, current and legacy clients, immutable fixture hashes, and the fleet lock. Both modes passed42/42. **10,399 comparisons, mismatches0**, including store, workspace and reply bytes; the only metadata normalization validates loopback endpoint fields. No cap refusals occurred in this pair. Compared with the preceding stage, the only three differences are the executable hash and the formerly refused search reply/result.

| Request | Loaded seconds | Mapped seconds | Ratio |
| --- | ---: | ---: | ---: |
| land-1 | 6.477 | 7.532 | 1.16 |
| land-2 | 9.133 | 9.083 | 0.99 |
| refresh-local | 66.919 | 107.004 | 1.60 |
| land-left | 7.279 | 6.577 | 0.90 |
| land-right-conflict | 11.589 | 70.837 | 6.11 |
| land-untouched | 20.372 | 33.688 | 1.65 |

Mapped U falls from84.547s in the control to46.657s after per-file reads, then33.688s after retry caching; the last pair's loaded U is20.372s. U child peak is1,187,676kB versus1,189,104kB at the preceding stage. Whole-prefix parent peaks are2,021,720kB mapped and6,458,624kB loaded. The existing generic workspace-new fallback causes that mapped peak and a6,711,164kB worker peak. This is an improvement, not a claim that all requests meet the1.2x speed target or1GB bar.

The separate full51 stage1 comparison has9157checks,21rawdifferences and0independentwrongbytes:2search-cap differences,3resolve-cap differences,13post-refusal read-cap differences,3missing refused-commit/base/store differences. Of the original64,44are gone and20remain; one pull-refusal check is new. Loaded passed51/51; mapped43/51. That full51 result is not relabeled as a stage2 full run. See `C27-S4-P0-Cove-U-table-1422.{md,json}` and the original64 accounting report.

Fresh-head1432 all1598/default builds,13runtime suites, text0/TCB/board/reuse/P7/snapshotU/nativeU/flat/refresh-keeps gates,23standard-axiom proofs and exact source/caller audit pass. The mandatory fuzz gate reports6passed,1documented expected failure (`C27-R-textgate-scope`),0unexpected failures. The earlier1422 stage2 refresh-keeps setup failure does not reproduce at1432. The separate pristine1432 comparison also passes: existing theorem statements, spec definitions, meaning and approvals unchanged; `meaning_exact=true`. See the gates JSON for the complete result.

Implementation landed as1439 with a stale flag on the intervening1438 workspace-adoption guard. A full cp-a backup preceded refresh to1440; every recursive-diff entry was reviewed and all own modules/reports stayed intact. The incoming guard and both own imports/caller are present. Fresh1440 builds1608/default,13runtime,allfocusedgates and23Std3 proofs pass; fuzz7pass,1knownexpected,0unexpected. Current gates are in `C27-S4-P0-U-retry-1440-gates.json`; only L1439 is being cleared. No unrelated file conflict is resolved.

Full refreshed-head1440 statement comparison passes against pristine1432: no existing statement/spec-definition/meaning/approval changes and meaning_exact=true. This head includes the intervening reservation and local-conflicts changes; both own proof modules remain byte-identical to1439.
