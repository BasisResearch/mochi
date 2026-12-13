# C27-S4-P0 mapped request speed hold

Owner: codex-s4p3. Lead explicitly rejected deploying mapped as the default
because the measured request times were5–11x loaded. Memory alone does not
meet this deployment gate.

## First step: restore loaded default

Bare `mochid serve` selects the loaded parent again. `--footprint` or the exact
environment value `MOCHID_FOOTPRINT=1` selects mapped. `--no-mapped` overrides
either opt-in. Unknown environment values do not opt in.

`mappedServeOptIn_eq` proves the restored boolean policy; `mappedServeOptIn_default`
proves the absent default is false. Both use no axioms. The original mappedServe
function and its four theorem statements/proofs are unchanged. No engine or
Mochi/Spec definition is changed. Kernel build passes with six threads.

The real startup-selection test retains its ten cases and all 70 comparisons;
only the expected default and unknown-environment cases change to loaded.
All four integration suites pass with environment unset (loaded default) and
with an explicit --footprint wrapper (mapped opt-in):eight runs, including
crash60 and resource limits. Text checker 0, TCB 74 entries/92 files. All Mochi
Lean source bytes match the actual815 baseline; the statement gate is recorded
in .lake/revert/statements.json. Refresh to817 changed only board data.

## Second step: speed gate before another default change

Profile Cove workspace-new and the README landing under mapped mode using
per-request CPU-clock call stacks, alongside the same loaded comparator.
Investigate repeated table/object decoding and full-load compatibility paths.
Make new implementations with equality proofs; preserve existing definitions
and theorem statements, use standard axioms only, and keep the engine gates.

Do not enable mapped by default again until a matched unprofiled comparison
puts every request-table row within about 1.2x loaded, with zero mismatches and
the mapped parent still under 1 GB. Changes816/817 board activity are preserved;
P4's owner definitions will not be rewritten. Existing read/plan functions may
be optimized by additive equal implementations and adapters.

Historical slow numbers are in C27-S4-P0-default.md. They are not deployment
approval. New timings, CPU attribution and proof/gate evidence follow here.

## First latency step: linear replay and one shared load

The rollback landed clean as 818. The mapped option remains opt-in throughout
this work. A root-only memoization trial is excluded: it left workspace-new at
65.431 s and status at 62.450 s, with an 857196 kB parent peak.

Launch-time `perf record` sampled the actual bounded planning children at 49 Hz.
The original mapped diagnostic run measured67.974s workspace-new,62.750s
status,259.788s README landing and129.588s post-land status. For the landing,
42.34% of sampled CPU time was in `List.reverseAux`; its increasing bursts
match replay appending each new record to the entire accumulated log. The
mapped land compatibility planner and repair guard also loaded the state
separately. These profiled timings are diagnostics, not the rollout comparison.

`FState.replayLinearGo_eq` and `FState.replayLinear_eq` prove that accumulating
the log in reverse and reversing it once returns exactly the old replay fold,
including failures and the full state. `FState.loadLinear_eq` proves equality
to `FState.loadB` on every pair of input arrays, without a validity premise.
`FState.loadB_eq_linear` is its compiler rewrite. The mapped land path explicitly
calls `guardStateLinear`, whose equality is `guardStateLinear_eq`, so this does
not rely on retroactively recompiling imported callers.

`planKey_land` identifies the existing land compatibility result.
`planSharedLand_eq` proves that one shared state for planning and repair
admission returns exactly `planRepaired` for every request and snapshot.
`opsSharedLand_eq` preserves the old machine operations. The integration theorem
`opsSharedLandPrepared_sound` keeps the existing successful-load, invariant,
canonical mapped-table and canonical text-index premises. All these proofs use
only `propext`, `Classical.choice` and `Quot.sound`; no additional axiom or
foreign primitive is introduced. Existing definitions and theorem statements
are preserved.

The first frozen step, before refreshing to 821, passed all eight integration
runs and 1281 Cove comparisons with `mismatches 0`. Its mapped parent peak was
776624 kB and the README landing took 65.357 s. Reads still took73.579/61.848/
77.531s. This is progress, not approval to enable mapped by default. Head821
adds other agents' read/reply improvements; its rebuilt binary and matched pair
are being gated separately before this step is landed.

## Fresh-head gated result

Frozen Linux server 892e27c0b6149ac964a6e5ff124eb1d7301d01304948c190f0355de1a2d29309
contains head 821 plus this step. The last refresh reached 823 and changed only
board/evidence files; runtime source is unchanged. The same frozen client and
server were used in both arms on fresh private Cove stores, one heavy run at a
time. The original fixture was unchanged.

| Request | Loaded seconds | Mapped seconds | Ratio |
|---|---:|---:|---:|
| workspace-new |7.573|65.376|8.633|
| status |10.602|51.860|4.892|
| README land |18.703|69.207|3.700|
| post-land status |10.475|62.730|5.989|

Parent peak:4,754,708 → 734,180 kB. 1,281 byte/store/reply comparisons,
**mismatches 0**. The compatibility land child remains explicit (6,138,852 kB peak);
aggregate sampled RSS 6,823,020 kB, aggregate PSS 6,200,489 kB. This is a parent-memory
result, not a claim that compatibility children fit under 1 GB. The earlier
reported 233 s mapped landing is reduced substantially, but reads remain above
the 1.2x gate. Loaded remains the default.

All 8 integration runs pass (remote/retry/crash60/limits in loaded default and
explicit mapped mode). The 10-case real startup test passes 70 checks with
mismatches 0. All 10 new proofs report only the standard three axioms. The
statement gate preserves 7619 old theorems and 173 Spec definitions, with
meaning_exact=true and no changed statements. Text checker 0; TCB 74 entries/92 files.
Full evidence is C27-S4-P0-speed-results.json. Timings are a single pair on a
shared host, with other proof work; this does not establish the default speed
gate. New measured read-cache work continues under P0.
