# Loaded flags without another loaded store

A missing flags table used to run `loadRowsAncB` in `rowsFor` before the
planning child started. The published snapshot stayed live throughout that
replay. On the frozen production copy, this added 126.3 seconds to the first
refresh and raised parent RSS from 6,725,824 to 14,184,720 kB. The table itself
contains only 271 flagged rows; the extra memory is the second loaded state
and its replay allocations.

`LoadedFlags.fromState` derives the table from the state already loaded for
the snapshot. It shares one writer index and uses the existing certified
historical key traces. `fromState_sound` proves `TabOK`; `fromState_eq_bootRows`
proves exact equality to the reference table. These require the existing
successful `FState.loadB` witness and `st.Inv`, and a successful direct result.
`reader_eq` and `withFallback_eq` complete the helper equalities. All four use
only `propext`, `Classical.choice`, and `Quot.sound`. Existing theorem statements,
Spec definitions, cache format, prefix checks, and compatibility behavior are
preserved. No axiom or foreign function was added.

The loaded server finishes a missing clean-boot table before listening,
including when the shared-row seed is skipped above `--boot-rows-max`.
The warmup log says `complete`; the listener retains the `ready` signal used
by startup probes. Ordinary one-landing extensions retain the existing path.
P5's deadline/retry policy and P6b's mapped refresh algorithm are unchanged.

## Measurements

The immutable copy has 1,722 landings, 162,669,477 object bytes and 94,583 log
bytes. Both daemon runs use `--no-mapped --hot --plan-pool 1 --boot-rows-max 0`.
The explicit zero forces a missing table; the normal threshold remains 2,000.
Production's exact override is an open question on the board. The measured
binary source is 1747 plus this change; final gates include P5's 1752 fix.

| Measurement | Before | After |
|---|---:|---:|
| Flag construction, retained-state native comparison | 87.863 s | 9.223 s |
| Native process peak | 13,869,608 kB | 6,797,568 kB |
| Flags during daemon boot | deferred | 8.738 s |
| First refresh, whole client call | 162.255 s | 26.216 s |
| Flags inside first refresh | 126.278 s | 0 s |
| Post-land refresh | 31.424 s | 28.527 s |
| Parent peak across boot and requests | 14,184,720 kB | 7,069,352 kB |

The native comparison forces all 271 rows (6,225 encoded bytes), with identical
SHA256 `a790a1618631f57bba2919752df4b5daf131bbaf7493f54b44a92d8dcc5b6367`.
The daemon comparison checks complete refresh/land replies, objects/log,
flags-file bytes, and 3,811 workspace files with executable bits and symlink
targets: **3,818 checks, mismatches 0**. Both leave the seed unchanged.

Observed boot times are 151.316 and 134.414 seconds. The loaded replay itself
is unchanged in this step; shared-host variation contributes to that difference.
These are aws-dev copy measurements, not serving-box measurements.

## Validation and next step

All modules (including ExitsKnown), `mochi mochid mogi leanfacts`, the default
build, the four axiom audits, text scan, TCB/board checks, the cold flags test,
five default integration suites, four hot suites, and mapped remote parity
pass. The statement gate checks 11,046 existing theorems and 173 Spec definitions:
no changes and `meaning_exact: true`. The mandatory fuzzer receipt is recorded
in the evidence JSON and board item before landing.

`tools/loaded_flags_test.sh` forces a missing cache on a non-clean concurrent
fixture, compares the complete reference table before listen, checks readiness
ordering, and verifies the first refresh performs no cold reconstruction.
`tools/diag/c31-loaded-flags` contains the retained-state native comparison.

Loaded boot is next. A separate replay profile attributes 39.75% of sampled
cycles to ancestor membership in `Env.hb` and 19.27% to list reversal. Its
entry is `FState.loadLinear`; the compiled `BootArrays` still calls the older
`FState.loadB`, so caller contexts must be checked before applying an existing
compiler replacement. User C call stacks were unavailable; these are leaf
sample counts. No boot-speed change is included here.

Merged-head verification: source step landed1760 and refreshed to1761, retaining P5 lane deadlines and P6b1757 flat refresh. All modules/native/default, standard-axiom audit, text0, TCB, board, targeted cold flags, default five suites, hot four, mapped remote and diagnostic build pass. Statement gate retains11046 original theorems/173Spec exactly. Mandatory fuzz18pass,2existing expected failures,0unexpected,exit0. The one stale read is acknowledged only after these merged-source gates. Loaded-boot item remains active.
