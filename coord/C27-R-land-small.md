# Small-land fixed costs (C27-R-land-small)

Build-read discovery was the largest individual function in the initial forced
small-land profile: 2.425–2.541 s, returning no reads for a README edit. It
converted base and workspace bytes into linked lists to compare files, and
built the import graph's nodes and adjacency array even with no Lean roots.

The new buildReadsBA compares both sides as byte arrays and returns before
parsing/indexing the import graph when the root list is empty. In a paired
same-state check, the original complete function took 3,608/1,089 ms and the
replacement 464/442 ms; results were identical. This phase case uses head 979.
Lean-file changes retain import closure computation and use the array comparison.

## Final complete HTTP comparison

| Arm, execution order | Wall s | Child planning s | Peak individual RSS KiB |
|---|---:|---:|---:|
| finalA | 12.754954 | 11.668 | 5,240,176 |
| controlA | 12.787041 | 11.874 | 5,226,600 |
| controlB | 14.552125 | 13.276 | 5,236,540 |
| finalB | 11.667716 | 10.483 | 5,232,000 |

Conservative per-arm minima: wall **12.787→11.668 s**
(8.8% lower), planning **11.874→10.483 s**
(11.7% lower). All four privately create clean 988, with zero
replans. Complete 493-byte replies, full objects/log stores and flags files are
byte-identical: **mismatches 0**. All results are retained; host load at each arm's
start was 4.08,4.83,5.30,6.00. These are copy measurements, not a production claim.

The final seed is a bounded Mochi pull of production through 987: 2,075 files,
22,518,513 workspace bytes, 163 historical flagged rows. The request is generated
from that exact decoded head, appending one README line and regenerating its
header import graph. It is not a captured production journal request.
The historical flags were built by the native daemon (38.657 s setup), then
metadata-validated by the fixture exporter. Every replay uses a fresh reflink
data copy, the exact same request/flags/limits, loaded hot mode and one child.
Boot and fixture construction are excluded from request clocks. The clock ends
after the complete HTTP body; phase clocks force full encoded results.

Both ELFs were rebuilt locally. Control source 986 and patched source 987 have
identical planner sources except this change (987 otherwise adds board records);
Mochid.lean itself is identical. They are not published box binaries.
No benchmark request writes to production. Source changes move only through
Mochi; fixture data copies contain no workspace source transfers.

Maximum individual RSS is 5,240,176 KiB
(5.00 GiB), including the loaded
reference state and inherited fork pages. It is not a sum of process RSS and
does not establish an under 1 GiB loaded daemon.

## Proofs and gates

BuiltRootsStream.go_eq relates the two-array walk to the original list walk for
arbitrary arrays, line lists and offsets, including embedded newline bytes.
same_eq, rootsA_eq and roots_eq preserve comparisons and root order/duplicates.
cache_lookup proves the array cache projects to the original fileAt reader.
buildReadsBA_eq preserves the complete buildReadsBM result for every input,
state, base and read list, with no new validity assumptions. Its empty-root
branch uses the definitionally empty import closure. Compiler equalities are
installed before the landing callers compile. The linked-call gate checks the
actual ELF's runLand→buildReadsBA→array cache/root path.

The original root/read bodies remain under distinct diagnostic symbols.
166 native comparisons cover missing and duplicate/reversed paths, absent and
malformed old lines, arbitrary bytes, empty/nonempty import graphs and roots,
bases and explicit read sets: mismatches 0. A final reversed pair of full HTTP
replays checks the complete reply, stores and flags as above.

Native build 1117, default build 526 and all 10 checks pass: differential, linked calls, remote,
retry, crash, limits, text 0, TCB and board (plus the native build check).
The independent statement gate pins 8,259 existing theorems and 173 spec
definitions: statements_changed [], spec_defs_changed [], approved_changed [],
ok=true. It adds nine proofs; 213 dependency fingerprints are informational
implementation-refinement changes. No existing source definition or theorem
statement was edited, no new axiom/FFI or pin exception was added, and the TCB
file list is unchanged by this change. The axiom union is the standard propext,
Classical.choice and Quot.sound.

## Handover and remaining work

Itemsc's workspace base 963, notes and scratchpad were checked first. Both its
land-HEAD-39301 and prod-a flag headers identify 664 landings; that harness also
needed an old source gate workaround. Its handover arrived in 987 and confirms
there was no successful current-history timing of its own: the one-change
head-built store hides per-change costs. This work uses full production history
at 979 initially and 987 for the final comparison, retaining our existing replay
harness. The original 10.935 s case was source 882/data 794 and is not compared
as if its fixture were today's head.

Other initial forced terms remain: reply 2.128–2.232 s, tree scenes 1.727–1.768 s,
P4 1.431–1.701 s, snapshot 0.926–1.063 s and retry 0.512–0.783 s. The combined
guard/packet group splits into guard 0.350 s, context 1.609 s and encoding 0.375 s.
IO boundaries change sharing, so these terms are not summed to predict HTTP time.
The reply and directory-context work are the next fixed costs to profile.

Reproduce with [the harness instructions](../tools/diag/c27-small-land/README.md).
Hashes, complete gate receipts, all four timings and process samples are indexed
in [the evidence JSON](C27-R-land-small-evidence.json).


## Final head validation

Refreshed through Mochi to 990, receiving the upstream shared boot/rows replay.
Native 1119, default 526, all 10 checks and the statement audit pass again on 990.
The audit still leaves 8,259 existing statements and 173 spec definitions unchanged;
additional proofs include the upstream boot work. A final 990 replay preserves
the complete response, stores and flags byte for byte (mismatches 0). Its 15.339 s
wall time was taken alongside the audit and is a correctness confirmation,
not another isolated performance comparison. The controlled timing table above
continues to identify its exact 986/987 binaries.


## Continuation after 993: fused base-tree analysis

The next forced phase ranking on locally rebuilt source 993 (production-history
copy 987) is reply construction 2.156 s, tree scenes 1.895 s, packet context
1.823 s, P4 1.659 s, snapshot 0.966 s, retry 0.611 s, packet encoding
0.582 s, report 0.362 s and guard 0.343 s. These are separate forced intervals,
not additive HTTP costs. A reply split also identified own-file setup at
0.677 s; it is unchanged in this continuation. P2 owns the size-dependent
snapshot/change work.

The fused `BaseScan.tree` used by tree-scene preparation had retained whole-list
root/location scans even though exact indexed variants of both projections
already existed. `BaseScanIndexed.tree` shares indexed root reachability and
location groups across the two projections. `tree_eq` proves equality of the
entire ordered pair for every operation list, by the existing projection
proofs. No validity, clean-tree or store/cache assumption is added. Both new
proofs use only `propext`, `Classical.choice` and `Quot.sound`. Existing shipping function
bodies and theorem statements are unchanged; `TreeScene.lean` adds an import
before its caller compiles. The linked-call gate reaches the new function
from `TreeScene.baseCompute`; the unpatched ELF fails this new check.

On the same loaded 10,502-operation tree, original-body timings are
2,117/2,102 ms and the indexed timings are 314/321 ms. Each clock includes
encoding both complete projections (49,997 bytes), with identical results.
The native differential now has 1,277 comparisons: the prior 166 read cases
plus 1,111 ordinary/malformed tree cases, including duplicate IDs, cycles,
orphans, moves/removals and conflicting locations. Mismatches are zero.

The same-head source-995 HTTP comparison, in execution order:

| Arm | Complete HTTP s | Child planning s | Peak individual RSS KiB |
|---|---:|---:|---:|
| afterA | 15.784341 | 14.127 | 5,259,880 |
| beforeA | 16.959909 | 15.620 | 5,257,716 |
| beforeB | 18.510724 | 17.491 | 5,265,780 |
| afterB | 13.807417 | 12.584 | 5,260,024 |

Both optimized runs beat both controls. Per-arm minima are **16.960→13.807 s**
complete HTTP (18.6% lower) and **15.620→12.584 s** child planning (19.4% lower).
These are observed same-session copy measurements; current load and source
boot preparation differ from the earlier 11.668 s record, which is not used
as the control. Start loads were 8.61, 7.92, 7.61 and 8.60. Keep the full table
when interpreting noise; the isolated tree improvement is 85% by minima.

All four replies (493 bytes), entire objects/log files and flags files are
identical. Each privately creates fresh clean 988, with no retry or replan,
one child and concurrent=1: **mismatches 0**. Both shipping ELFs are local
rebuilds from the same source base 995; the only planner source differences
are the new module and `TreeScene` import. `Mochid.lean` is byte-identical.
The exact immutable production-history seed/request/flags are the 987 fixture
above. Boot (roughly 50–55 s) is excluded. Maximum individual RSS is
5,265,780 KiB (5.02 GiB), including loaded reference state and fork pages.
No production benchmark write was made.

The subsequent [reply/context investigation](C27-R-reply-context.md) corrects
the packet-context attribution above: its clock included final destruction
of the loaded state. Retaining the input outside that interval shows that
packet context itself takes microseconds. Reply construction and P4 were
the remaining measured fixed groups. This continuation leaves the reply
functions and P2's size-dependent snapshot work unchanged.

Final head-999 gates pass: native build 1,125, default build 526, 1,277 native
comparisons, linked calls, remote/retry/crash/limits integration suites, text 0,
TCB 77 entries/95 files and board. Refreshed both trees through Mochi after the
source-995 comparison; the pristine head-998 planner and our head-999 planner
differ only in this patch's two Mochi files (999 is a board update). The final
statement audit preserves all 8,286 existing theorem statements and 173 spec
definitions, adds exactly the two equality theorems, and reports no statement,
spec, meaning-fingerprint or approved changes. No pinned exception is used.

The final source-999 replay on the same immutable fixture also creates fresh
clean 988, with identical complete reply, objects/log and flags, zero replans
and mismatches 0. Its HTTP wall time is 10.652230 s and child planning
9.484 s. This is a combined-head correctness confirmation, not a controlled
performance pair; upstream optimizations and host load also changed.
