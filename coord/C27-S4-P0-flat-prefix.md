# A live flat-line table for mapped land

The mapped daemon previously kept the boot tip's flat-line table only for
checkout. Land rendered the old line graphs even when their ids were already
in that valid table. After a delivery the table stayed at the old tip, so a
checkout at the new tip rendered its graphs too.

The new FlatAdvance module proves its complete table step equal to loaded
`TabI.step`. A checked immediate-parent frame reuses unchanged file ids; other
entries use the canonical read, using `R.head` when it names the requested tip.
The id-to-byte-pair callback equals `fileLinesARd`. LandTable uses it for the
snapshot and unresolved-conflict check, preserving all hash, retry, report,
append-frame and repair certificates. `planTableLand_sound` / `planTableLand_eq` identify the
complete result with the old guarded planner. Canonical definitions and old
theorem statements are unchanged; no axiom or TCB primitive is added.

Mochid publishes flat ids with the matching snapshot and rows, advances them
after delivery, and pins the matching table for each worker/read request.
The parent retains ids and metadata, never per-file FRC graphs or a loaded
store. Initial validity is `buildFlatPrefix_ok`, growth is `flatPrefix_extend`,
and moving the table is `advanceFlatRd_ok` / `advanceFlatRd_main`. The assumptions are the
existing successful load, Inv/RelF2, agreeing reader and valid key/table
caches. No global linear-history premise or new hash inventory premise.

Seven requests on the immutable Cove 16894 copy, same 28641738 candidate binary
in both modes, pinned f782 client, `--hot --plan-pool 1`, serialized harness:

| Request | Loaded s | Mapped s | Ratio |
|---|---:|---:|---:|
|workspace-new|4.392|3.247|0.739|
|status|3.062|5.410|1.767|
|first README land|15.027|8.803|0.586|
|status after first land|3.268|6.180|1.891|
|second README land|16.372|9.527|0.582|
|status after second land|3.710|6.939|1.870|
|workspace-new after both lands|4.992|3.512|0.704|

Parent HWM 4,788,472 → 901,700 kB across all seven (mapped 923,340,800 bytes, below
1 GB). Original-four peak 4,747,000 → 899,320 kB. Each candidate arm has 2,562
comparisons, mismatches 0; all three cohorts' outputs/files/stores agree.
Pristine 978 mapped lands were 11.320/13.477 s and later checkout 8.443 s;
those are a separate control run. No timing change is attributed to unchanged
rows on this shared host. The second land and later checkout demonstrate
cache use after deliveries, not only at boot.

Head 979 gates: 1,226 native jobs, 114 capstones using standard axioms only,
text 0, TCB 74/92,
8,235 old theorem statements and 173 Spec definitions unchanged, 24 added
theorems, `meaning_exact: true`;
all four integration suites in loaded-hot and mapped-hot (8 runs), 36 refresh
and 24 typed comparisons with 0 mismatches. Final refresh audits gated source digests before
landing. Loaded remains default because gates' status rows remain over 1.2×.

A merged 989 repeat (binary d840d8c5, same flags/client/fixture) gives lands
17.575 → 14.610 s and 17.728 → 13.544 s, parent 4,866,048 → 900,024 kB;
2,562 comparisons per arm, mismatches 0. The initial 360 s loaded-boot allowance
expired; unchanged-flags retry completed at 752.170 s. Startup had one 5 s
native sample at 60 s, long before requests; see loaded-boot989.md. Mapped
boot 118.744 s. This merged result is distinct from the isolated 979 control;
shared-host timing variance is not attributed to unchanged code. Loaded
remains default: mapped status 7.038/7.999/8.609 s versus 6.682/4.542/4.577 s.

A separate nonlinear-delivery Cove check on 28641738 kept the parent under
895,584 kB; the branch committed with expected flags. This is a memory check,
not a same-binary branch latency comparison.

Head 995 merge gates pass: native build 1,199 jobs, all 677 source modules,
114 capstones plus every added theorem use standard axioms only; text 0;
TCB 74/92. The 8,235 baseline theorem statements and 173 Spec definitions
are unchanged, with meaning_exact true. All four integration suites pass
in loaded-hot and mapped-hot, plus 36 refresh and 24 typed comparisons
with zero mismatches. The complete receipts and added-theorem list are in
the results JSON. These gates include P7's loaded-land optimization from
993; Cove timing above remains explicitly the same-binary 989 comparison.

Final head 996 merge gates also pass: 1,238 native jobs, all 678 source
modules, all 8 hot integration runs and all 60 focused comparisons.
The same 8,235 old statements and 173 Spec definitions are unchanged;
69 additions use only standard axioms, as do all 114 selected capstones.
Text gate 0; TCB 74/92. This includes P2's loaded declaration-reader change.
The opt-in daemon binary is frozen at
`ws/s4p0-snap-fresh/.lake/flat-prefix/head996/bin/mochid`, SHA256
`953930b03fa8e467081d457110d9ea5ac8bd7a131628d7c7c0774ada0e29288f`.
Loaded remains the default; select mapped mode with `--footprint`.

Head 1006 merge and compact-route integration pass: 1,249 native jobs,
all 684 source modules, all 8 hot integration runs, and 60 focused
comparisons with zero mismatches. The baseline 8,235 statements and 173
Spec definitions are unchanged. All 225 selected and added theorem checks
use standard axioms. The compact route receives the table from the same
pinned publication as its reader; basisTab_advanceFlatRd_eq proves its
basis canonical after delivery. The status basis cache policy is unchanged.
Final gated binary: SHA256 `ec09091d5f03e875ad1ebe68e457b97a401246b9afab44bfd0b0e8eea2e90288`,
`ws/s4p0-snap-fresh/.lake/flat-prefix/head1006/bin/mochid`.
The earlier 996 binary above predates this compact-route integration.
Loaded remains the default. The next combined Cove comparison includes
current compact status and pinned legacy status, with retained bases in
parent memory. No default-readiness claim is made for that pending matrix.

Final refresh to head 1011: all 740 gated daemon/spec/test inputs are
byte-identical to the passing 1006 build. Only board/docs/machine work
arrived; current TCB and board checks pass.
