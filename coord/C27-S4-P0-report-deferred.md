# Deferred refresh report expansion (base 1386)

P0 owns this isolated callback/compiler change. P5/P7 algorithms and gate-owned table/cache code are unchanged. Loaded remains the default. The latest full51 result is still head1324: 9157 checks, 19 resolve/cap-dependent mismatches and no independent wrong-byte replies.

`RefreshReportDeferred.result` reuses P5 flags-only reporting and expands the old change only when the conflicted continuation observes it. In the clean continuation, `readResult` does not observe that value. Six universal equalities prove exactly the old refresh behavior for arbitrary reads; no cache or store invariant is assumed. The csimp equality is imported before existing callers; generated `RefreshAll.c` calls the new function. No old definition or statement changed.

Isolated original-Cove first14-request experiment (serial lock, current+legacy, six threads, pool1, original caps; no other own builds/tests/requests during measurements):

| arm | refresh wall s | worker CPU s | parent peak kB | worker peak kB |
| --- | ---: | ---: | ---: | ---: |
| loaded candidate | 46.778 | 44.15 | 4883496 | 7156304 |
| mapped 1386 control | 97.449 | 95.89 | 1002336 | 3229980 |
| mapped candidate | 91.967 | 88.39 | 995128 | 3188548 |

Observed refresh wall improvement 5.6%, measured worker CPU improvement 7.8%. One run per arm on the shared host, not a stable speed guarantee; mapped still 1.966 times loaded here. CPU sampled at200ms by own PID/starttime, excluding waited-child totals; the final worker interval can be missed.

Same-binary loaded versus mapped: **5173 checks, mismatches 0**. AB: same5173 checks, only the intentional binary-hash difference; every reply/workspace/store byte is equal. Original fixture objects/log SHA256 unchanged. Private evidence `.lake/report-prefix1386/pair.json`; frozen candidate `.lake/report-deferred-head1386-after/bin`; all1551 namespace/default targets passed. The broad historical-base candidate was measured and held (coord/C27-S4-P0-land-base-memo.md); it adds735096kB to the U worker and is not activated. Only report deferral lands here.


Fresh-head validation at1405: **all1571 namespace targets + default build pass;13 runtime suites pass** across default, loaded-hot and footprint-hot. Reuse/P7routes/tableU/snapshotU/flat-parent/nativeU/refresh-keeps/negativeflat pass; `no_sorry_text:0`; TCB94entries/114files; board344items. Six kernel equalities all Std3. Old source patch is exactly one RefreshAll import; other changes are reviewed upstream1405. GeneratedC calls the deferred singleAny, and the broad landing cache has no source or call site. All frozen source hashes remain exact. Evidence: [gate receipt](C27-S4-P0-report-deferred-gates.json). Deployable box-native binaries: `.lake/report-deferred-head1405-after/bin/{mochi,mochid,mogi,leanfacts}` in the P0 Cove workspace. Loaded default and opt-in flag are unchanged. Ready for fresh-head landing; the complete same-binary51request comparison is next.
