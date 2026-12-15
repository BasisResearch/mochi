# Cove refresh: arrays and a request-local conflict scan

On a private hosted-Cove copy at source head1481, refresh is **13.095 → 4.827s median end to end**. All three candidate samples are below5s:4.827,4.726,4.875s. The previous-head samples are13.095,12.573,13.195s. Client peak is97.9MiB. Maximum sampled daemon parent+child PSS is **3.488 → 1.748GiB** (49.9%less). The lead's earlier baseline was10.9s/3.56GiB; the contemporaneous same-head control above is used for this comparison.

This table is a full client talking to a private loopback daemon, using the existing Cove seven-command harness. It is not a WAN refresh measurement. The separate public internet clone arm and compression landing1477 are in `C27-R-cove-remote.md`.

## What was held

The project has123initial changes,1295files and47,931,139object bytes. In an owned native child, coarse function-boundary `/proc` measurements showed:

| Holder/phase | Before child-private MiB | After MiB | Increment |
| --- | ---: | ---: | ---: |
| Request `InputB.toInput` |0.5|992.6|992.1|
| Full checkout `viewFilesAny` |1468.8|2412.1|943.3|
| Replacement array checkout `viewFilesAnyBA` |535.8|551.4|15.6|

The ordinary refresh converted every workspace byte to `List UInt8`, then rendered a second whole checkout the same way before comparing files. A list cell has much more overhead than a byte; those two materializations account for about1.9GiB of private memory. The array path avoids both and converts only changed Action writes. The remaining loaded state and transient graph work are still large; this is not an under1GiB mapped-parent claim. P3 owns that work. Peak PSS samples occur every100ms and are lower bounds; simultaneously sampled PSS is summed, never fork-shared RSS.

The first array-only implementation measured5.326s/1.780GiB. The remaining repeated main conflict-presence scan cost about0.5s. `RefreshUndecided.Cache` now holds its thunk once per request, shared by the initial base/head checks and final side-writes check. A function-returning experiment was arity-expanded by Lean and allocated its thunk per lookup; the published record boundary prevents this. Generated C has a one-argument `prepare` owning `lean_mk_thunk`, and a two-argument `Cache.get` without thunk allocation.

## Proved equality and assumptions

New source is `Hot/RefreshCheckoutB.lean`, `Hot/RefreshUndecided.lean`, and `Remote/RefreshCheckoutB.lean`. The only edit to existing verified-library source is one import in `Remote/ReplanMemo.lean`, before its callers compile. Existing theorem statements and Spec definitions are unchanged.

* `landStoreCheckoutB_eq`: exact snapshot/merge actions, including the recovery fallback.
* `refreshOnCheckoutB_eq`: exact complete refresh actions, reusing the existing proved array checkout/sync/drop/keep helpers.
* `RefreshUndecided.prepare_eq`: every cached lookup equals the old conflict-presence scan, for arbitrary states and change IDs.
* `refreshActsCheckoutB_eq`, `refreshSidesCheckoutB_eq`, `refreshSidesCachedB_eq`: exact routing and side writes.
* `planRefreshCheckoutB_eq`, `mkOfResolveCT_eq_refreshCheckoutB`: unconditional complete-plan and whole-function equality to the previous planner.

Internal cached consumers require equality of their supplied reader; `prepare_eq` establishes that certificate. The complete planner has no new assumption, no invariant/collision premise, no new axiom or trusted entry. Standard axioms only. Dirty-base/multiple-head/non-hot/no-table/error paths retain the reference fallbacks; measured memory reduction is for the ordinary loaded path. Lost-edit guards, duplicate-path behavior, refusal messages, action order, table handling and admission remain the reference behavior.

## Evidence

Native differential: **62,908cases,1032successful refreshes,0mismatches**. The reference module compiles before the new compiler substitution. It compares complete encoded plans including batches/refusals/server/client actions. Fixtures include stale/missing snapshots, conflicts/missing text, malformed/duplicate paths, invalid bases, both hot settings, absent tables, and identical bytes with replacement line IDs or a new inode. Binary sync/drop/keep is checked separately. Deliberate invalid-UTF8 text-conflict rendering exposed an existing panic on both old/new arms; this separate issue is recorded on `C27-R-binary-conflict-render`, with the original noisy trace retained privately. The clean62,908case suite emits no panic.

All seven commands' client-visible outputs match exactly. Canonical objects/log files match exactly. **7799client files match literally**; the14expected differences are only private remote URLs and URL-bound status caches. Every refresh used a full backup and recursive diff, and asserted the uncommitted edit survived. No production Cove writes. Both binaries come from source1481, with independently mutable build caches. The control removes only the three new modules and one import; all893old Lean source files match after removing that import.

Source1481 full audit PASS:10014existing theorem statements and173Spec definitions unchanged, meaning_exact true. All eight new lemmas use only propext/Classical.choice/Quot.sound; no_sorry_text0, TCB94entries/118files, native/default builds, four ordinary and four hot integrations PASS. Standard regression runner:7pass,1known expected C27-R-textgate-scope,0unexpected failures.

After those gates, isolated captured-RPC ABBA (not full-client timing) was control9.402/10.860s versus candidate4.801/4.622s; medians10.131->4.712s. All four reply bodies have SHA256 `6e79fd5f645479f295f271be085b1396513308dfa7759dd608bf36d4412f9988`. No own build/audit/test overlapped those timings.

Publication workspace then took a second whole backup/protected refresh to1492; full recursive diff andSHA checks preserved all14ownfiles. The only inherited change to an existing spec-package Lean file since1481 is tests' ReplyEffect proof/refusal census update. Both rebuilt native binaries remain exactly identical to the measured ones. A fresh1492 control, removing only this patch, is used for the final current-head statement audit. All peer machine/box scripts, TCB notes, and P3's new BasisSaved source remain intact. Aggregate raw data and binary hashes are in `C27-R-cove-refresh-memory-evidence.json`; `tools/diag/c27-cove-refresh-memory/README.md` describes reproduction.

Final1492 audit: 10023old theorem statements and173Spec definitions unchanged, meaning_exact true. Refreshed-head native rebuild and eight-lemma axiom census PASS; no_sorry_text0, TCB94entries/118files. Measured and publication binaries are byte-identical; ordinary/hot runtime results apply to those exact binaries. Final regression result is recorded on the board.
