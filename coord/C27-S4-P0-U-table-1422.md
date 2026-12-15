# Per-file table reads during snapshotU

Owner: codex-s4p3. C27-S4-P0-U-table. Historical base1422 measurements; submitted with the combined1432 proof modules. See C27-S4-P0-U-retry-1432.md for the final candidate.

The live-U profile found that the existing `leftAlone` read clean files through historical snapshots and that `UntouchedRd.snapshotTab` abandoned the complete flat table whenever any side patch existed. The new `Foot/PatchFlatLand.lean` uses existing `fileLinesTab` for each unpatched file, retains the original patched reader for present keys, and retains the old reader on table misses. The tree read and every surrounding guard, retry, report, callback and fallback remain the reference behavior.

The following kernel-checked theorems use only `propext`, `Classical.choice`, and `Quot.sound`: `fileLines_eq`, `snapshot_plain_eq`, `snapshot_eq`, `leftAlone_eq`, `leftAloneIf_eq`, `checked_eq`, `acts_eq`, `tryLand_eq`, `nativePlan_eq`, `plan_eq`, and `plan_sound` in namespace `Mochi.Foot.PatchFlatLand`. Premises are the existing state invariant, reader agreement and partial flat-table validity; the complete planner uses the existing `RelF2`, `InvSnap`, key-cache validity and `TabIFor` contracts. No premise was strengthened. Partial tables and patches are allowed. Existing definitions and theorem statements are unchanged.

The sole existing-source change is a `Mochid` import and substitution of the inner bounded planner call. The outer `AttemptMemo.refresh` and all guards are retained. Loaded stays the default; this does not enable mapped mode by default or alter P5/P7/gates algorithms.

Full all-namespace build and default build pass. Private frozen evidence is in `.lake/u-table-head1422-{before,after}`; serial Cove prefix evidence is in `ws/s4p0-cove-green/.lake/u-table-prefix1422`. This is not the full51 green comparison.

## Serial Cove prefix result

| Row | Loaded candidate | On-disk control | On-disk candidate |
| --- | ---: | ---: | ---: |
| U land (seconds) | 24.118 | 84.547 | 46.657 |
| U planner child CPU (seconds) | 22.19 | 75.51 | 38.92 |
| U child peak (kB) | 5,539,432 | 1,177,464 | 1,189,104 |
| Refresh (seconds) | 68.796 | 106.167 | 106.755 |
| Whole-prefix parent peak (kB) | 6,440,952 | 2,010,548 | 1,948,332 |

U is44.8% faster, still1.93x loaded. U child peak increases11,640kB (about1%); whole-prefix parent peaks include the existing generic workspace-new fallback, which remains above the memory bar. All42loaded requests pass. Both mapped arms pass every mutation and U preservation; their only failed row is the inherited forge-search30s cap. The new code does not alter that route.

Control versus candidate:10,399checks,1difference, solely the intentional executable hash; **10,398 behavior/store/workspace checks, mismatches0**. Same-binary loaded versus mapped:10,399checks,2differences, search result/out from its cap; **independent wrong bytes0**. Every other reply, final objects/log, workspace file, base, and non-endpoint metadata byte matches. Original fixture hashes unchanged. SixLeanthreads, pool1, current+legacy clients, original caps, serial fleetlock; no own concurrent native tests/builds/Mochi requests during measured requests.

This is a partial speed improvement, pending fresh-head gates. The full51 comparison remains blocked by separately owned read/resolve/generic-workspace routes and this U row is not yet within1.2x loaded. Loaded remains default.

## Complete staged51 comparison and gates

All local gates pass: full/default builds,13runtime suites, reuse,text0,TCB,board,P7/U/flat/nativeU/refresh-keeps,11Std3proofs and exact source/caller audit. Source and all4native hashes equal the measured candidate. See `C27-S4-P0-U-table-1422-gates.json`.

Complete51pair:9157checks,21rawdifferences,**0independentwrongbytes**. Searchcap2,resolve cap3,post-refusal readcaps13,missingcommit/base/store3. Original64:44gone,20persist,1newpull-refusalresultcheck. Loaded51expected replies,mapped43; no failures filtered. FullU49.015s mapped/23.579s loaded. Wholeparentpeak2,006,180kB mapped/6,428,088kB loaded; genericworkspace route remains above bar. See `C27-S4-P0-Cove-U-table-1422.{md,json}` for every request/peak and timing qualification.

Production writes were paused during this historical measurement, and resumed with1432. This evidence is submitted with the fresh1432 combined candidate. Priorrefresh1805.685s cap/no writes; fullrecursive diff0/empty,all5editedhashesunchanged. The current fullbackup is retained.
