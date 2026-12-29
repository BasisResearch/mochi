# Replay and load observations

## Baseline at change 2217

The [module census](census-2217.csv) covers all 1,126 Lean sources under spec except
the Lake configuration. It counts 257,926 lines and estimates 99,212 proof lines.
The proof column counts written theorem, lemma and example blocks by syntax.
Comments, nested declarations and equation clauses make it approximate. The statement
gate separately checks 11,855 existing theorems under Mochi.

Build all Mochi modules and the imports of the development drivers first, including
CoveLink, C27LandReadsBaseline and MmapCheck. From spec run
`lake env python3 ../tools/proof_census.py -j 4`. Use trusted sources only.
The tool checks a temporary copy of each module with its original name under
Lean 4.34.1, one Lean thread, asynchronous elaboration disabled, and compiled
imports. Wall and user seconds include import and startup. The last command samples
`IO.getNumHeartbeats` in thousands of raw ticks. This includes probe overhead and
any evaluations. It is a module measure. Sum of user times was 930.575 s.
Search/Check (180.439 s) and ResolveCostCheck (106.495 s) alone account for
286.934 s. Avoid reading that as proof cost. CliProof leads by estimated proof
lines (1,243), followed by Foot/After (958) and Impl/Proof/SnapshotMain (884).
The KeyEnv module profile attributed 117 ms to simp and 126 ms to tactic execution.
Profiler buckets can overlap.

## Architecture and ownership

| Observed cluster | Law and pilot | Owner |
| --- | --- | --- |
| 41 explicit replay openings in 20 files, counting `unfold FState.replay` and `simp only [FState.replay]` | Successful replay exposes exactly a decoded submit or a land and its log write. Use KeyEnv.replay_ids and grow_replay. | proof-arch |
| Sequence invariants and observations | Any predicate preserved by one successful step holds after a successful fold. Observations depending on the input sequence use induction with the exact intermediate state. Test tinv_replays and anc_replay. | proof-arch |
| Seven explicit load openings including the existing load_ok proof | Use load_ok for successful loads. Every record's table lookup agrees with the frames used to construct that table. Test changes_load and order_load. | proof-arch |
| 34 pairs of result equality and memo soundness in Remote/ReplanMemo, ReplanDelta and ReplanPrepared (12, 12, 10) | For every successful memo refinement, preserve the first projection and soundness of the returned memo. Test mk and landChecked. Keep additional callback hypotheses local to the projection that needs them. | proof-arch |
| 35 references to preHint2 outside its definition, including 31 conditional priorLanding lines | Under load and extension evidence, replace a hinted lookup by the prior landing observation. Respect the second extension. Use the existing PreHint theorem at the state the caller actually built. | Mochi proof cleanup (Astra high) |
| Agent.CliProof and ExitsKnown, NativeThin in Foot/LandReportThin | Project successful command observations once. Transport ExtraThin through reply_thin and check replyDirect_eq and ResolveTabReply. | Mochi proof cleanup (Astra high) |

The four literal stock definitions in EverydayIndexed and ResolveTabReply have eight
named certificate theorems. They are distinct from the 46, 22 and 16 file-mode
twins reported by HOST. Preserve existing contracts. For new refinements prove
the observation at the changed operation and transport it to callers. Check
statement and meaning drift before expanding a family. HOST still owns modes
and Mochi Perf owns ReportRd staleness. See coord/tasks/C31-proof-architecture.json.

## Replay pilot

Primary measure is the number of maintained proof lines, including setup.
Both blind proposals separated a successful transition from its log update.
A binary relation closed under log replacement suffices for growth. It loses
the lookup witness required by the disk index. A success view indexed by the
record and final state retains both, without requiring a premise about arbitrary
log replacements. This follows the view style of [Gonthier and Mahboubi](https://doi.org/10.6092/issn.1972-5787/1979).
No search or computation over a closed store is required.

* Use `cases FState.replayed h` for one successful step. The submit witness
  names the state before writing the log. Keep the final state in the goal.
* Use `FState.replays_preserve` for an invariant, including growth from a
  fixed start. Empty input is the identity.
* Use `refine FState.replays_induction ?_ ?_ ?_` for observations of a
  sequence. The tail starts after the log update. A repeated key matters
  for the first submission and the last text, which have opposite bias.
* Leave error-sensitive simulation such as sfold_sim separate. Successful
  replay alone gives no equality between the error messages of two machines.

| Statement-identical clients | Old body lines | New body lines |
| --- | ---: | ---: |
| KeyEnv and HeadAt, one step and fold | 42 | 10 |
| After and LandState, one step and fold | 58 | 10 |
| Grow, one step and fold | 28 | 6 |
| DerivedSnap.tops_replay | 25 | 9 |
| ChangeIx, Reads, TextOwn, DerivedOps, one projection each | 169 | 59 |
| IxFile.resolved_replay, held out until the other projections compiled | 37 | 9 |
| All 16 | 359 | 103 |

Counts here start after the proof header or with the first equation.
The entire new shared module costs 67 lines, including comments and blanks.
Across the [old](replay-old.csv) and [new](replay-new.csv) modules, total source
fell from 5,454 to 5,276 lines, including imports and setup. Estimated proof
lines fell from 3,249 to 3,042. Heartbeats fell from 157,371 to 153,209 in
the reported units. Sums of per-module minimum user seconds were 5.928 and
5.643, with wall sums 7.497 and 7.169. Three alternating pairs on the build
Mac used two workers with one-minute load averages 3.79/3.97, 4.29/4.19 and
4.19/4.72. These timings do not establish a whole-build speedup.
The axiom reports for 22 results and callers matched.

## Replan trial

Expanding the dispatch match directly in Delta worked but cost more lines.
Reusing Delta by simplification in Prepared failed to identify the two
elaborated checked results. Neither variant was adopted. Keep equivalence and
soundness separate when only the equivalence assumes a thin callback.
