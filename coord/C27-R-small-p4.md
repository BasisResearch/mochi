# Small-land P4: ranking at 1039, integration at 1099

P4 preparation is the largest remaining fixed phase. Its unchanged-file
comparison renders both complete file bodies as linked byte lists just to
test equality. `Hot/P4Array.lean` compares the original line IDs and byte
arrays directly. Each array result is delayed and cached; differing files
reuse it for the old byte-list fallback, with no repeated graph flattening.

The retained original/new/new/original complete-P4 comparison on the same
source is **4,062/3,998 ms original versus 987/1,035 ms new**, with identical
complete workspace paths/bytes and ordered dropped-proof lists: mismatches 0.
Both new calls beat both controls; per-arm minima improve by 75.3%.
Complete HTTP results and final gates are recorded below.

## Ranking and chosen term

Refreshed through Mochi to source 1039 and cloned an exact private
production-history copy at 1039. The fixture has 2,194 files, 23,544,951
workspace bytes after the generated README edit, 172 historical flagged
landings, and 10,643 tree operations. It has the full history, rather than
one synthetic snapshot. No production benchmark landing was made.

The daemon now calls `ReplanViewsLoaded.guardedU`. The diagnostic was updated
from the earlier planner to that current path. A clean-base land computes
prepared P4 in its overlap preflight and calls P4 again in `landChecked`;
the native call paths confirm both. The following independent forced
intervals retain loaded inputs, tree memo and preflight result through opaque
IO references read after the clocks:

| Phase | First run ms | Second run ms |
|---|---:|---:|
| Prepared P4 preflight | 6,526 | 4,509 |
| P4 inside ordinary landing | 5,981 | 4,762 |
| Build-read discovery | 3,958 | 3,743 |
| Reply | 2,340 | 2,214 |
| Snapshot | 2,265 | 1,969 |
| Tree scenes | 996 | 946 |
| Extend and retry | 785 | 1,301 |
| Report | 785 | 434 |
| Undecided/overlap gate | 527 | 430 |
| Guard | 419 | 588 |
| Field status | 101 | 102 |
| Packet encoding | 32 | 55 |
| Prior-landing search | 4 | 4 |
| Retained packet context | <1 | <1 |

These intervals change sharing and allocation and are **not additive**.
The separately forced current whole-planner packet takes 13,249 ms and is
253,279 bytes with a batch. Loading, flags replay and workspace construction
are setup and are excluded. P2 owns whole big-land attribution; this patch
changes the fixed P4 reader shared by small and large requests.

A retained P4 split measured directory preparation at 300 ms, path lookup
at 9 ms and graph comparison at **4,161 ms** for **1,366 equal Lean files**.
The old path-map experiment was therefore not repeated. A speculative whole
snapshot pointer shortcut was also left out: this history's `headIs` is
`none`, so a linear-history alias is not an adequate explanation or fix.

## Exact refinement

`P4Array.sameLines_eq` preserves equality of ordered line IDs and raw bytes
for arbitrary lists, including embedded newlines and duplicate IDs.
`same_eq` also preserves missing versus present empty results.
`compareLines_eq` preserves the entire old Boolean and both delayed fallback
renderings. `step_eq`, `rebase_eq` and `run_eq` preserve the complete existing
per-file, workspace and P4 results for arbitrary states, bases, file lists
and path tables.

`step_eq_array` and `run_eq_array` install the compiler substitutions. The
early import in `LandHB.lean` is needed for both the already-defined ordinary
P4 function and the subsequently compiled cached-tree caller. Existing
production function bodies, theorem statements and spec definitions are
unchanged. All eight new production proofs use only `propext`,
`Classical.choice` and `Quot.sound`, with no additional state, cache or
clean-tree assumptions and no new trusted entry.

The native suite makes **244,378 comparisons, mismatches 0**. The 20,901 new
P4 cases cover arbitrary bytes, duplicate/reordered IDs, embedded newlines,
absent versus empty lists, missing texts/inodes, invalid bases and malformed
or duplicate path tables. Four complete cases actually replace a contested
theorem proof; a positive assertion prevents vacuous fallback coverage.
The literal original comparator/step/run live under independent reference
symbols with equality proofs and no compiler rewrite targeting them.

The linked checker follows both shipping callers through the new step and
comparison, checks the native array-equality primitive, and verifies that
the original reference still uses the original byte-list renderer. The
unpatched 1039 daemon fails the new check as expected.

## Complete comparison and gates

All 18 runtime/build checks pass: native 1,165/default 585, 244,378 native
comparisons, new positive/negative call checks and prior-call regressions,
ordinary and hot remote/retry/P4/crash/limits suites, text **0**, TCB
**80 entries/98 files** and board. The complete statement audit against
pristine 1039 preserves all **8,430** existing theorem statements and **173**
spec definitions, adds exactly the eight equality proofs and reports no
meaning-fingerprint or approved changes. No pinned exception is used.

Both shipping ELFs are local rebuilds of source 1039; the control is frozen
before the patch. Identical immutable seed/request/flags were used with fresh
private loopback loaded-hot daemons, one planner child and forced complete
HTTP bodies. All own builds stopped before the timed series; boot is excluded.

| Arm, in execution order | Complete HTTP s | Child planning s | Peak individual RSS KiB |
|---|---:|---:|---:|
| afterA | 14.178242 | 12.696 | 5,372,364 |
| beforeA | 20.779651 | 19.276 | 5,353,288 |
| beforeB | 14.805477 | 13.683 | 5,383,620 |
| afterB | 18.683630 | 16.582 | 5,381,628 |

The first pair improves by 6.60 s; the reverse pair regresses by 3.88 s.
This does **not establish a consistent complete-HTTP speedup**. All timings
are retained. Start loads were 8.31, 10.06, 14.38 and 11.49. The corresponding
child CPU samples are 12.09, 18.67, 13.16 and 15.60 s. Every daemon installed
the same 172-row flags bundle and 2,194-file snapshot table before `ready`;
the logs do not support a missing-cache readiness explanation.

All four receipts are fresh clean **1040**, concurrent=1 and zero replans.
The entire 495-byte reply, objects/log files and flags files are byte-identical:
**mismatches 0**. Maximum individual daemon RSS is **5,383,620 KiB (5.13 GiB)**,
including loaded reference state and fork pages.

To isolate the prepared reader inside a real plan, a second diagnostic
compares complete current planner packets on one retained state, in
original/new/new/original order. Only the prepared P4 reader varies; ordinary
P4 inside `landChecked` is optimized in both arms, and tree views are prepared
outside these clocks. Original-reader times are **8,749/8,595 ms**; new-reader
times are **7,895/7,819 ms**. All four complete **253,279-byte** packets are
identical, mismatches 0. This narrower comparison demonstrates about **0.8 s**
less planning work from the prepared reader, without claiming to reproduce
the entire unpatched daemon. Its reference reader is independently retained
and proved equal to the old reader; no compiler substitution targets it.

The first comparator prototype did not share its array rendering with the
differing-file fallback. It was revised before any full HTTP replay. Its
preliminary component measurements are retained separately in the evidence;
the results above use the final per-side cache. The final diagnostic addition
was rebuilt and rechecked after the HTTP series, preserving the frozen
shipping binaries and all earlier timings.

See [the diagnostic instructions](../tools/diag/c27-small-p4/README.md).
Complete receipts, hashes, comparisons, clocks and gate results are in
[the evidence JSON](C27-R-small-p4-evidence.json).

## Integration at head 1099

Both the working and pristine baseline workspaces were refreshed through Mochi
to 1099, without copying source. The production Lean delta remains only the
new P4Array module and its early import. Main and Mochid are byte-identical to
pristine head, including the loaded publication-before-acknowledgement fix.

All **20** integration gates pass: native 1,175/default 604, the 244,378 native
comparisons and linked positive/negative regressions, all eight ordinary/hot
remote suites, the complete cache-reuse suite (mismatches 0), the 18-check
read-after-land regression (mismatches 0), text 0, TCB 80/98, and board. The
matching-head audit preserves **8,478** existing theorem statements and **173**
spec definitions, adds exactly the same eight P4 equalities, and reports no
statement, spec, meaning or approved changes. No exception is used.

The former refresh blocker F1575417 was settled by its active owner P5 in
**1096** before P7 needed to repair it. Production log/path history identifies
P5's cache-validation assertions (1054/1068/1080/1093) and textnote/P6's
phase-clock side (1090). Inspection of the actual resolution and the passing
cache-reuse test confirm both intents survive. P7 made no competing edit to
that script. The subsequent official refresh succeeded.

A final retained complete-P4 comparison with the integrated **1099** binary
on the same immutable **1039** full-history fixture measures original
**3,402/3,252 ms** versus array **925/933 ms**
in original/new/new/original order: **71.6%** less by per-arm minima,
complete output mismatches **0**. Setup is outside the clocks and no own
build/cache publication runs during this series. An earlier extra timing
overlapped my cache publication's default rebuild and was discarded; its
raw log remains in the evidence. The 1039 complete-RPC table and its mixed
result remain unchanged; this final comparison measures P4, not whole RPC.
