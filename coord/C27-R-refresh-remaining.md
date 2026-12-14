# C27-R-refresh-remaining: indexed lenient tree reports

Owner: codex-s4p2. The lead assigned the remaining 103.807 s refresh after
926 shipped in production build930. Claim landed cleanly as937. itemsC,
P6's footprint tables, P5's replan implementation and the commit lane are
outside this change. The broad C27-R-refreshcost item remains active.

## Rank and selection

The retained exact804 production-copy fixture is the same full1534-file
checkout used for847/889/926. The previous merged927 sample had cold rows
57.871 s and child45.903 s. A new perf-instrumented927 replay measured
66.048 s cold /45.995 s child /112.065 s request; small proof builds overlapped
that diagnostic, so it is not a quiet rollout sample.

The diagnostic now uses the actual926 byte-array/hash loader rather than the
old list lookup. Its IO boundaries deliberately materialize results and change
sharing. The phases below rank that diagnostic; they must not be added to the
HTTP timing. Total wall68.41 s, peak4524284KiB.

| Cold phase | Seconds |
| --- | ---: |
| FState.land / dependency snapshots |20.197|
| FState.submit |13.447|
| Tree cleanliness |13.002|
| Stale witnesses |8.099|
| Object construction |6.384|
| Line cleanliness |1.606|
| Object decode |1.239|
| Writer index |0.473|
| Frames |0.165|
| Records |0.002|

In the actual child, reference aliveTargets' filtering was23.26% of cycle
samples and Tree.Op.inode14.34%; list membership was another17.64%, shared
with other callers. Those are leaf samples, not a callgraph attribution of
all membership work to trees. Repeated lenient tree/conflict reports are the
largest identified unowned family in this45.995 s child. The caller still
used the reference per-inode scans, list-root tests and pairwise location
searches, even though strict TreeK.flatten already used flattenF. Native
inspection confirms headClean calls flattenF in BOTH control and candidate;
this is not another missing strict-flatten import fix.

Selected the general lenientTree and treeConflicts report algorithms. The
existing cold snapshot landing, submission and strict cleanliness functions
are unchanged. Native paired head-tree comparison (9927 operations) in both
orders: reference conflicts+lenient4816/4826ms, indexed883/827ms; exact lists,
1641 lenient entries, zero conflicts. This is a component measurement,
separate from the full HTTP replay below.

## Change and proof

New spec/Mochi/Impl/Agent/TreeReportsFast.lean groups ops by inode and entries
by location. Root membership uses existing growS and its equality proof.
It preserves all ids and order, the exact root-walk fuel, clash suffixes,
removed/orphan/cyclic parents, duplicate ops and malformed histories.

Seven new equality lemmas:

- locationGroups_get and locationGroups_any;
- lenientPlacesG_eq;
- treeConflictsG_eq and lenientTreeG_eq;
- treeConflicts_eq_G and lenientTree_eq_G (the csimp entry replacements).

Every equality is unconditional for arbitrary lists of tree operations.
There is no validity, acyclicity, uniqueness, loaded-store or provenance
hypothesis. The implementation reuses TreeFast's groups/placeOfF, dedupN,
growS and their existing proofs. No new axioms, externs or implementation
escape hatches. Existing definitions and theorem statements are unchanged.
The only edit to an existing library file is one import in Agent/Cli.lean,
before the report callers compile. Native checks verify undecided,
viewFilesAny, openRowsWithY and treeConflictPaths reach the new functions.

Native generated differential:2000 cases,271 dirty, mismatches0. It includes
empty and duplicate-id histories, self references, removals, orphan and cycle
parents, parallel places and clashing names. The oracle retains the original
function bodies under separate names, so csimp cannot rewrite both arms to
the new entry point. Its two alias-equality proofs are checked as well.

## Full replay and gates

Final measurements and gate receipts are recorded in the adjacent
C27-R-refresh-remaining-evidence.json. The matched936 control and candidate
come from identical source except the new module and one import. Source937
adds only the board claim, so all old spec sources are byte-identical to936.
The source audit found673 existing Lean files byte-identical, with only the
single import added to the674th.

Replays use a fresh private loopback daemon and clients, never production.
The immutable804 objects/log hashes and fixture match the previous reports.
The full receipt, all134 flags and unchanged objects/log bytes must match in
every arm. Boot is outside the request. A batchless request has no publication
or replan. Peak individual RSS includes inherited/shared pages; parent and
child RSS must not be added. Fleet host load is uncontrolled; replay arms
run sequentially with no other memory-heavy job from this worker.

Reproduce: tools/diag/c27-refresh-profile/README.md and
 tools/diag/c27-conflict-enum/replay.py. The report does not claim seconds-scale
refresh or under1GB loaded memory: remaining cold replay is separate work.

## Matched ABBA results on936

| Order | Binary | Cold rows (s) | Child (s) | Whole request (s) |
| --- | --- | ---: | ---: | ---: |
|1|control|61.127|50.620|111.779|
|2|indexed|85.076|23.363|108.460|
|3|indexed|71.634|25.052|96.705|
|4|control|65.369|45.959|111.352|

Mean child48.2895→24.2075 s (**49.87% less**). Mean whole request
111.5655→102.5825 s (**8.05% less**). The unchanged cold modules have
byte-identical generated C, but cold timing is higher in the candidate arms;
there is no claim that those phases improved or an established explanation
for their timing difference. All four complete receipts,134-row tables and
store hashes match. Every arm is batchless, with no wait, replan or publication.
Peak individual process across this quartet:9275252KiB (**8.846GiB**).
The indexed-only maximum is9269224KiB; there is no memory reduction claim.

Original936 gates:8012 old theorem statements and173 Spec definitions
unchanged, meaning_exact true. Seven new lemmas standard axioms only;
no_sorry_text0; TCB and all compiled-call checks pass. Default/native builds,
DAEMON=1 remote, retry, limits, crash recovery and both native differentials
pass. Crash run:60 edits/64 attempts/6 kills/6 quiet checks; every acknowledged
landing present exactly once, two retries answered with the original change.

Integration moved to fresh941 after P3 restored boot stamps and P5 landed new
replan helpers. Every other owner's source is retained. The117-module proof
closure is byte-identical, and the final existing-source edit is still only
one import; the four new/changed P5 runtime modules are not replaced. Fresh941
full statement/runtime gates and a separate merged production-copy replay
are recorded in the evidence, rather than attributing other owners' gains to
this patch.

Final941 gates:8093 old theorem statements and173 Spec definitions unchanged,
meaning_exact true; exactly the same seven lemmas added. All seven use only
propext/Classical.choice/Quot.sound; no_sorry_text0; TCB74 entries/92 files.
Native/default, compiled report/889/926 callers, all four integrations and
2328 native cases pass again. Final crash:60 edits/65 attempts/6 kills/6 quiet
checks, every acknowledgement exactly once. Relative to pristine941,684
existing Lean sources are byte-identical and only the import in the685th
changes. See source audit and proof-closure receipts in the evidence.

Final merged941 replay (integration evidence): **80.276 s** request,
59.342 s cold rows,20.913 s child; boot39.926 s is outside the request.
Full reply/134 flags/store bytes and all1534 checked-out files match, no
wait/replan/batch/publication. This includes concurrent P3/P5 changes and
is separate from the isolated936 ABBA attribution above. Binary:
`/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-refresh-remaining/mochid.head941`
SHA256 `d0e5133d31c62baa4977646f6754205df0856efc4e5946537dd74ab9169a9371`.

The broad seconds-scale refresh goal remains open. This landing removes the
largest identified unowned child cost. Cold snapshot replay/strict cleanliness
remain; mapped footprint tables and itemsC stay with their owners.

## Source landing945 and declaration notice

945 landed without code, field or tree conflicts. It had only L945's stale
declaration witness `main` through concurrent944 (Kraken). Revalidated from
fresh head946 without changing any source file. Its117-module proof import
closure is byte-identical to the passed8093/173 gate. The intervening existing
library edit is only KeyWrite's compatibility import; daemon C sources and
Mochid source are unchanged. Native/default,standard axioms,text0,TCB,linked
callers,all four runtime suites and2328 cases0 pass again.

Final946 native replay: **84.691 s** request,63.218 s cold,21.454 s child,
37.102 s boot outside the request; complete reply,134 flags,store bytes and
all1534 checked-out files identical, no wait/replan/batch/publication.
The binary measured and ready on aws-dev is
`/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-refresh-remaining/mochid.head946`
SHA256 `cb01e579c163f062560e41d4f3bf38d78f2e8da2fc167d7a4848fdf6df77819e`.

Independent intervening dependency cost for lead/Kraken/P6: Compat.StringTrim
imports Lean. The native ELF grew11849912→127477576 bytes. That source is
retained; the final sample does not show a boot slowdown (37.102 s versus
39.926 s previously). This size change is not attributed to the tree-report
patch. See final sample RSS in the evidence; the loaded-memory goal remains
with P3 and mapped boot tables with P6.

The fresh open-item query confirms **there is no L945 item**, open or closed.
945's raw flags are clean, with no stale/file/tree/field conflict; the extra
`decl_stale main` notice caused exit3 but is not an actionable landing item.
The server refused `resolve L945` as unknown (exit1, nothing written), so no
repeat is needed. This documentation-only receipt records the fresh946
revalidation and measured final binary. All946 Lean source hashes remain
identical, hence this receipt changes no theorem statement or Spec definition.
