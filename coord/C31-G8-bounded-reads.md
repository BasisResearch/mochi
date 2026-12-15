# C31-G8: bounded mapped reads

The Cove copy passes all 22 read kinds cold and cached: **44 complete loaded-reply comparisons, mismatches 0**. Cold peak is **1.315 GiB RSS / 1.483 GiB combined daemon-and-child PSS**; cached peak is **1.307 / 1.475 GiB**. Each request ran under the existing 2,048 MiB private-memory cap.

Cold conflicts no longer force a loaded `FState`. The planner folds one key across the landing prefixes and retains Boolean flags, then releases that graph before the next key. The row proof derives the existing flag-table contract. Main dependency order and line ranks are checked at runtime; a declined admission follows the original planner. Conflict rendering retains change metadata; forge provenance retains id/agent/intent without operation bodies. Whole-view reads release file graphs between files. Raw JSON encodes one byte at a time, and JSON/wire HTTP replies go straight into byte arrays, avoiding linked byte lists for the 103 MB raw and 95 MB bundle replies. Checkpoint routes also release file graphs between files.

`ColdRows.cold_sound`, `PrefixClean.keyTrace_sound`, `ColdBad.flags_conflicted`, and `RdMachine.planBoundedReads_eq` prove the cold path against the loaded reference. `ConflictsStream.items_eq`, `OwnerSlim.answerFrom_eq`, `RawStream.encodeBytes_eq`, `RdMachine.boundedForgeReply_eq`, `RdMachine.boundedForgeProtoReply_eq`, and `specialFootReplyBounded_eq` cover the streamed consumers and complete reply bytes.

Assumptions are the existing `RelF2`/`InvSnap`, successful `loadB`, `Rd.Agrees`, `KeyCache.Valid`, and `TabIFor` contracts where required. No new healthy-prefix or cache-correctness premise is introduced. The rendering/encoding equalities are unconditional. All 75 new proofs use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`); 9,704 existing theorem statements and 173 spec definitions are unchanged. `no_sorry_text` is 0; TCB check is clean (94 entries / 114 files). Default build and `mochid mochi mogi` pass with six Lean threads.

Native checking covers 1,733 branching and malformed histories, including UTF-8/byte escaping and 14 forge queries through JSON, HTTP and wire versions 2/3: 517 cold admissions, 1,216 declined or rejected histories, mismatches 0. All eleven isolated runtime suites and the merged CLI GET parity suite pass. The integrated rerun passed all eleven suites on its first attempt; the extra CLI GET suite matched 40 HTTP and 9 CLI replies.

## Measurements

Cove seed: 16,894 landings, 290,421,291 object bytes, 3,832,599 edits; largest key has 1,723,910 operations. No saved flags or footprint directory were supplied for cold boot. The cached run supplies those artifacts from the identical raw store. OS page caches were not flushed on the shared machine. This is a working-set test, not a cold-disk timing claim. Reads run serially in private COW stores under both fleet locks; all raw store hashes remain unchanged.

RSS is the maximum per-process request peak (fresh child HWM, parent sampled RSS); PSS is the sampled sum across daemon and planning children at 100 ms. Boot HWM is reported separately. Wall times include HTTP delivery; host load was not controlled, so these are observed timings rather than paired speedup estimates. `show`, `raw` and `blame` use `README.md`; file-at uses change 16894 / inode 3818012; diff shows change 16894; search uses `Mochi`.

| Read kind | Cold s | Cold RSS GiB | Cold total PSS GiB | Cached s | Cached RSS GiB | Cached total PSS GiB |
|---|---:|---:|---:|---:|---:|---:|
| raws | 3.839 | 0.854 | 1.168 | 4.478 | 0.896 | 1.441 |
| bundle | 18.410 | 1.315 | 1.483 | 21.099 | 1.307 | 1.475 |
| headck | 12.168 | 0.758 | 1.041 | 12.156 | 0.723 | 1.024 |
| headck-stream | 8.645 | 0.702 | 1.110 | 7.145 | 0.683 | 1.024 |
| histories-path | 6.981 | 0.720 | 0.826 | 5.216 | 0.734 | 0.826 |
| file-at | 3.082 | 0.616 | 0.635 | 2.208 | 0.617 | 0.654 |
| proto-raws | 5.312 | 0.910 | 1.185 | 3.705 | 0.925 | 1.205 |
| proto-bundle | 23.783 | 1.278 | 1.447 | 19.820 | 1.302 | 1.469 |
| show | 0.818 | 0.579 | 0.709 | 0.479 | 0.637 | 0.775 |
| log | 0.033 | 0.579 | 0.577 | 0.013 | 0.637 | 0.453 |
| diff | 2.699 | 0.656 | 0.676 | 2.256 | 0.653 | 0.785 |
| obligations | 1.038 | 1.168 | 1.215 | 0.625 | 1.171 | 1.208 |
| files | 0.640 | 0.490 | 0.630 | 0.592 | 0.549 | 0.691 |
| changes | 4.652 | 0.638 | 0.656 | 3.567 | 0.605 | 0.648 |
| blame | 7.856 | 1.172 | 1.232 | 7.169 | 1.176 | 1.230 |
| history | 4.726 | 0.699 | 0.956 | 3.876 | 0.737 | 0.787 |
| histories | 6.487 | 0.730 | 0.789 | 5.006 | 0.719 | 0.797 |
| tree | 0.572 | 0.491 | 0.616 | 0.480 | 0.550 | 0.691 |
| search | 2.489 | 0.516 | 0.715 | 1.782 | 0.550 | 0.753 |
| raw | 0.575 | 0.490 | 0.608 | 0.565 | 0.549 | 0.691 |
| forge-conflicts | 2.764 | 0.736 | 0.791 | 2.039 | 0.722 | 0.768 |
| conflicts | 178.600 | 1.280 | 1.420 | 24.838 | 0.814 | 0.935 |

Cold boot: 84.056 s, HWM 0.944 GiB. Cached boot: 34.799 s, HWM 0.929 GiB.

The same-base loaded oracle peaks at 8.956 GiB during cold conflicts; its resident state keeps other reads above 4 GiB. The earlier mapped cold control hit the cap at 2.533 GiB. The memory bound here applies to these Cove mapped reads; admission failures preserve the old fallback and can still require the loaded path. Metadata work trades memory for repeated scans, so the cached conflicts timing is not claimed as a latency improvement.

## Evidence and reproduction

Exact integrated native binary: `/tmp/bounded-read-p5-integrated-bin/mochid`, SHA-256 `05e362feeee4df0577868449c55e0cb0c788d951d912d2c83c0d4225005d0a0a` (refreshed base 1391, merging both 1386 refresh memoization and 1387 CLI GET dispatch with bounded-read landing 1389). The table above is from this integrated binary; the initial pre-merge run remains in the original measurement JSON.

[`C31-G8-bounded-reads.json`](C31-G8-bounded-reads.json) records every wall/peak, complete-reply hash, seed hash, loaded oracle and excluded unsupported diagnostic response. [`C31-G8-bounded-reads-gates.json`](C31-G8-bounded-reads-gates.json) records the source hashes, all new proof axioms, statement check, native fixtures and all eleven passing runtime suites. Full HTTP bodies were compared in bounded chunks as well as by length/hash/headers.

`tools/diag/c31-bounded-reads/measure.py` creates each private COW store, takes both fleet locks without holding one while waiting for the other, applies the memory cap, samples child RSS/PSS, and shuts down only its own daemon. `compare.py COLD/result.json CACHED/result.json OUT.json ORACLE/result.json ...` checks all bodies and the bound. `build.py OUT Check.lean` links the native checker from the built workspace; `Probe.lean` scans per-key rank admissions on a private store. No production processes or store files were modified. The refresh to 1391 followed a full COW workspace backup and full `diff -r`; the daemon conflict was merged with all three sides preserved.

## Integrated conflict resolution

The refreshed daemon preserves every bounded-read route and both concurrent fixes. [Integrated measurements](C31-G8-bounded-reads-integrated.json) contain the fresh 44 complete loaded-reply comparisons and updated per-kind peaks. [Integrated gates](C31-G8-bounded-reads-integrated-gates.json) record the exact merged source hashes, repeated statement/axiom/native/runtime gates, extra CLI GET parity test, and full backup/diff evidence. The statement check reports no written statement or spec definition changes; its informational transitive fingerprints include concurrent implementation edits since 1364. No persistence or stamp interface changed.

Code landed as **1389**, with the merged daemon and repeated gates landed by clean resolve **1395**. That resolve closed `F1634291` and `L1389`; workspace status at base 1395 is clean with no base conflicts.
