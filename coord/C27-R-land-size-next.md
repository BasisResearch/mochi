# Big-land declaration spans after996

Owner: codex-s4p2. Board: C27-R-land-size-next. Claim1013, isolated
baseline1002, final integration1012 plus the claim. P7's fixed per-land work,
P5 replan machinery, itemsc, mapped tables, and the commit lane are untouched.

The change removes repeated list searches from declaration spans. The first
same-snapshot declaration-reader pair is4200->3851ms; its ABBA mean is
5088->4069ms, with shared-host drift retained below. Full request timing has
not established an overall speedup: the isolated full-plan means are
19830.5ms before and20607ms after. The small control stays14519/14581ms.
The benefit established here is reduced span cost and growth with file size.

## Remaining-cost ranking

The reconstructed production795/base793 request is replayed against immutable
production prefix794:450 ordered reads,2590 edits,1523 files, approximately
19.88MB encoded input. The original RPC metadata was not retained; absent
facts/policy/import data are not claimed to reproduce the original incident.
The small control appends two README lines at head794,1513 files, no explicit
reads. All daemon replays use a fresh private copy, one request, one planner
child, hot loaded mode, six Lean threads, and unchanged caps. Production is
not benchmarked or modified.

| Forced phase, ms | Big | Small |
| --- | ---: | ---: |
| Tree preparation |3699|3572|
| Fields |1752|1795|
| P4 |1809|1815|
| Snapshot/merge |1617|1448|
| Report |803|432|
| Declaration reads |3968|637|
| Declaration witnesses |3|0|
| Own dropped-file check |741|663|
| Tree-conflict predicate |624|0|
| Report JSON |338|331|
| Landing events |507|414|

These are forced diagnostic projections, with recomputation, rather than an
additive breakdown of a daemon RPC. The legacy unshared final guard in the
driver is excluded from the daemon timing claim. Declaration analysis is the
largest term growing with written/referenced declarations. P4 and snapshot
costs are close to the small control and are left alone.

The big request writes33 declarations and uses91, with span preparation in
71 paths. A separate detailed control takes877ms preparing those paths; the
first path's543ms includes shared history grouping, and the2156-line Mochid
serial takes256ms. Used-span extraction still takes221ms after that diagnostic
force. The candidate sample gives681ms preparation and167ms used spans; the
host also speeds up on unrelated phases, so the same-snapshot comparison is
the stronger component comparison.

## Cause and exact refinement

`fwdOK` searches the serial list for both endpoints of every edge, then searches
again for their positions. The linked `spanUse` calls the original quadratic
`spanIn`: `spanUse` was defined before `spanIn_eq_spanInF` installed its compiler
substitution. Adding that substitution later does not update the compiled
caller. Both effects grow with serial length and the declarations asking for
spans.

`Hot/SpanRanks.lean` builds first-occurrence anchor ranks and checks the same
edge predicate by map lookup. Its span reader uses the existing one-pass
position scan plus stable first-occurrence hash deduplication. The old serial
replay, tombstones, conservative fallback, first-match delayed path lookup,
result order, and multiplicity are retained. First occurrences preserve
`List.idxOf` even on duplicate serial IDs; no uniqueness premise is added.

One import before `ResolveOwn` is compiled installs the two equal substitutions
for the actual current reply. `check_calls.py` checks the linked grouped-span
preparation and current reply, rejects the old binaries, and confirms that the
span reader reaches the new scan. The separate996 cache caller check also
passes. Existing function bodies, theorem statements, and Spec definitions
remain unchanged.

All proofs are under `Mochi.Impl.Agent.SpanRanks`: `numbered_lookup`,
`positions_get`, `idxOf?_eq`, `forward_eq`, `fwd_eq`, `prep_eq`, `inside_eq`,
`use_eq`, `withTable_eq`, `spanPrep_eq_ranks`, and `spanWith_eq_ranks`.
They hold for arbitrary histories, serial lists, delayed tables, duplicate or
missing entries, and malformed inputs. They add no state-validity premise,
cache invariant, hash axiom, or trusted function. Only propext,
Classical.choice, and Quot.sound occur.

## Measurements

The independent baseline is compiled before importing the new substitutions
and retains996's declaration-line cache. On the same loaded snapshot all four
reader runs produce the identical2336 ordered pairs, checksum3487444660:

| Reader order | Time, ms |
| --- | ---: |
| Old |4200.052|
| New |3850.994|
| New repeat |4287.395|
| Old repeat |5976.010|

ABBA mean5088.031->4069.194ms (-20.02%); the first pair improves8.31%.
The slower last control is retained. These component figures are distinct
from the complete daemon results.

Forced native scaling on4000 lines gives129.111->0.915ms for edge validation
and38.040->0.166ms for span extraction. The tests cover missing/reversed and
repeated endpoints, duplicate serial IDs, empty lists, invalid and valid
histories, deleted tombstones, fallback multiplicity, and missing/duplicate
path entries. All29520 native comparisons have mismatches0. Timers invoke an
IO callback to force the computation after the clock starts; earlier direct
pure-let numbers that were hoisted are discarded.

| Isolated source1002 daemon runs | Plan, ms | Full HTTP, s |
| --- | ---: | ---: |
| Before big |19221|20.578|
| After big |20658|22.078|
| After big repeat |20556|21.747|
| Before big repeat |20440|21.703|
| Before small |14519|15.610|
| After small |14581|15.581|

Every run is fresh clean795. Within each workload the entire reply, objects,
and log are byte-identical. Three complete259184-byte guarded Plans also agree
(SHA256 ae766b9444b78e5e12e49288868ee49c0185400c45cb0a004727af23c01736a0).
The latest isolated control20440ms and candidate20556ms are similar. No
repeatable whole-RPC speedup is claimed.

The final matched source1012 pair gives18990->17344ms planning (-8.67%),
20.402->18.338s HTTP. Its boot times51.857/39.359s also differ, so this
single final pair does not override the noisier isolated ABBA record. All
8 full RPCs are fresh clean795 with exact replies, objects, and log by
workload. Each of the6 big RPCs separately verifies the original450 ordered
reads and all2590 edits/texts; only the deliberately retagged intent is excluded.

Maximum process HWM in the matched final pair is4,979,708/4,988,136KiB
(4.749/4.757GiB); parent HWM is4,678,056/4,663,288KiB (4.461/4.447GiB).
All big replay peaks are4.75-4.77GiB. These are loaded-mode copies; fork-shared
pages are included and processes are not summed. No memory reduction is claimed.
The new maps are local to span preparation/extraction, with no retained global
cache. The final binary SHA256 is
e62d7508dc05889bd992a57e72fed87e7cde7b6ac78c779da5ee2b83c19f33c5;
the matched baseline is
ec09091d5f03e875ad1ebe68e457b97a401246b9afab44bfd0b0e8eea2e90288.

## Gates

Final native1119 and default527 jobs pass. The semantic gate checks8345
existing theorem statements and173 Spec definitions: statements_changed[],
spec_defs_changed[], meaning_exact=true, meaning_changed[], approved_changed[].
Exactly11 theorems are added. All11 use only standard axioms. no_sorry_text0;
TCB79 entries/97 files from the integrated head, with no entry added here;
board and linked caller checks pass. All four ordinary and all four hot
integration suites pass, as do29520 native cases. The existing search-index
check also reports1869 declarations,2477 use edges,0 mismatches.

All1342 Lean sources are unchanged through these gates and the final replays. The peer daemon
source is byte-identical to1012. The only existing runtime source edit is the
new import; the other existing Lean edit is the read-only LandCost diagnostic,
which can now profile the retained request without loading a second archive.
The adjacent evidence JSON contains complete run records, binary hashes,
standard-axiom reports, memory measurements, and final copy comparisons.

Source, diagnostics, report, evidence, and completed board item are this landing.
