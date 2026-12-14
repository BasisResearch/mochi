# Small-land snapshot comparison without cached byte lists

The [compiler-controlled whole-land table](C27-R-small-five.md) answers the
requested five pairs against 1097. Unmodified head 1141 wins all five:
median complete HTTP **18.82 → 12.12 s**, median planning **17.10 → 10.21 s**.
The source revisions include intervening changes. All project native objects
were rebuilt with the same GCC 15.3 compiler, driver and flags.

The snapshot refinement then wins all five pairs against those same head
controls. Median HTTP is **12.12 → 10.51 s (13.3% lower)** and median planning
**10.21 → 9.01 s (11.8% lower)**. Median paired ratios are **0.910 HTTP** and
**0.910 planning**. The fifteen fresh runs alternate A/B/C then C/B/A; the
five B head observations are explicitly shared. Every result is retained,
including the first group under substantial host contention and one near tie.

| Group | Head HTTP s | Array snapshot HTTP s | Head plan s | Array plan s |
|---|---:|---:|---:|---:|
|1|16.535|10.507|13.676|9.007|
|2|10.786|9.813|9.246|8.411|
|3|10.326|10.309|9.055|8.843|
|4|12.117|11.025|10.212|9.595|
|5|13.542|11.247|11.746|9.762|

## The actual fixed-cost ranking

The ranking uses the real forked daemon callback. The first native source 1134
trace gives snapshot construction/validation **1,434 ms** of task CPU, tree-scene
preparation 1,061 ms, actual P4 1,006 ms and retry recognition 968 ms. Reply construction
is an inclusive 2,217 ms composite: thin-store conversion 519 ms, reply setup and
separate hunk, declaration, event and JSON pieces. Opening that composite leaves
snapshot/validation as the largest remaining block selected for this cut.
Inclusive nested scopes are not summed.

A standalone profile initially put build reads at 2,120/2,264 ms. Native inspection
showed that its cold state was promoted through a reader-valued thunk. The real
daemon's state and maps are already thread-shared, and actual build reads cost
554 ms. That [cache candidate was set aside](C27-R-small-view.md); its production
edits were reversed and its source preserved through Mochi in a separate
workspace. Fresh standalone states alone did not reproduce the daemon's sharing.

The first native snapshot comparison also mixed cached Clang objects with
changed GCC objects. It is preserved as historical evidence. After rebuilding
**all** project native outputs uniformly, unchanged hot machine code matches.
The final same-compiler native trace gives:

| Nested phase | Original task CPU ms | Array task CPU ms |
|---|---:|---:|
| Cached line-update fold |340.134|81.095|
| Snapshot core |843.491|634.782|
| Snapshot construction |1140.594|1000.855|
| Full snapshot/validation |1266.472|1127.071|

The line fold is **76.2% lower**; the complete snapshot/validation scope is
**11.0% lower**. These are actual callback-thread counters. GDB stops affect
traced wall, so the full HTTP comparison above uses independent untraced runs.
Probes make no inferior calls or native file changes. Both traced lands have
identical complete replies, objects, logs and flags to the untraced controls.

## Refinement and gates

The original cache check materializes linked byte lists from every cached line
array, including unchanged files. `SnapshotMemo.lineOpsTA` uses the existing
proved `BuiltRootsStream.same` array comparator. Changed files and absent-cache
cases keep the original fallback and exact alignment memo.

Two unconditional production equalities preserve the **entire build/memo pair**:

- `Mochi.Impl.Agent.SnapshotMemo.lineOpsTA_eq`;
- `Mochi.Impl.Agent.SnapshotMemo.lineOpsT_eq_array`.

They use only `propext`, `Classical.choice` and `Quot.sound`. No cache-health,
valid-state or memo-soundness premise is added. Existing definitions and theorem
statements are unchanged. The compiler equality precedes its snapshot caller.
The linked check follows the boxed callback through its lambda into the array
comparator; an independent literal old body remains in the diagnostic. The
unpatched daemon fails the new check.

At source 1141, the native suite passes **250,048 comparisons, mismatches 0**,
including 5,670 full snapshot cases with 4,602 changed results. Cases cover missing
and malformed caches, arbitrary bytes/newlines, duplicate line IDs, carried
build state and invalid alignment memos. Prior P4 proof replacement checks stay
live. All 22 integration gates pass after uniform native rebuild. The exact
matching-head audit preserves 8,619 old theorem statements and 173 spec definitions,
adds only the two equality proofs, and reports no changed meanings or approvals.

The immutable full-history fixture is 1105 plus a private empty merge 1106;
2,271 files, 24,600,608 workspace bytes and 188 flagged rows. All fifteen normal
lands are fresh clean local 1107, generation 0, concurrency 1, zero replans.
There are **56 exact non-self full-byte comparisons plus 8 trace comparisons,
mismatches 0**. Maximum individual sampled RSS is **5,578,092 KiB (5.32 GiB)** for
this loaded history copy, including fork-shared pages; it is not summed.

Final integration refresh reached 1180 without conflicts. Final gates and the
matching-head statement audit are recorded in [the evidence](C27-R-small-snapshot-evidence.json).
Controlled performance remains explicitly source 1141, with fresh local native
objects; these are not timings of the deployed production binary. The native
cache's compiler profile is not changed or uploaded as part of this source fix.

At final source 1180, all 24 integration, native, link, negative-control and
hygiene gates pass. The matching-head declaration audit preserves all 8,760
existing theorem statements and 173 spec definitions, adds exactly the two
snapshot equalities, and reports meaning_exact=true with no changed meanings.
Main, Mochid and C support match the official baseline byte for byte; the only
production source difference is the added snapshot function and its proofs.
All 611 project native objects report GCC 15.3.0.
