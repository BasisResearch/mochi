# Replan analysis after 841

This follow-up keeps the complete current-generation plan, allocation, FIFO order,
policy checks, retry recognition and WAL machine. It removes operation-past
expansion from land reports, uses presence tests when only paths or validity are
needed, and retains directory-graph validation across attempts.

The matched fixture is the same production prefix794 and generated formatting
request used for841's32.578s/24.187s comparison. It is a stress test generated
from a production view, not a capture of the107s/646s incidents. Source and
binary versions are recorded separately; intervening main changes are not
credited to this follow-up.

The phase profile at880 found full candidate `changeOf`/`expandF` taking5–11s.
The actual line-graph order/rank/chain checks took3/1/3ms. The discarded theory
that those checks dominated is not the implementation. `ResolveThin.report`
already avoids the operation-past expansion on resolve; this change gives the
concrete land callback the same proved compact-change contract.

Presence and typed-path checks previously constructed every file's byte lists
and checkout content to inspect `isNone` or discard the contents. The replacement
checks graph validity and text membership. Missing text and conflicted graphs
still follow the old failure branches. A syntactic parser support proof shows
that every declaration id comes from its input lines; requests touching no Lean
line skip declaration extraction, while all other requests keep the original
indexed declaration analysis.

The directory cache holds at most four immutable input-array references. Exact
array equality validates every hit; `withPtrEq` is the existing standard equality
shortcut, with a complete comparison as fallback. Both clean and broken results
are cached. No hash or disjointness assumption is used. A changed directory graph
misses the cache and is checked normally. Every new candidate batch is still
replayed on the current state.

The first implementation that encoded tree-operation keys was rejected: their
operation-past lists made serialization itself expensive, and that binary
regressed. The shipped transport instead captures the base/head input references
in the parent and sends only answers for those references. It never serializes
the tree keys. `restore_answers_sound`, `packet_roundtrip`, and `restored_sound`
prove this binding; cache entries that cannot be bound to those inputs are
simply dropped. The old document-alignment memo remains bounded8MiB. These
private child packets do not change the public protocol.

Main proof entry points:

- `Presence.file_eq`, `typedPaths_eq`, `fieldStatus_eq`, `undecided_eq`.
- `Search.DeclSupport.fileDecls`, `DeclSkip.reads_eq`.
- `ReplanDelta.reply_report_eq`, `ReplanDelta.mk_eq`.
- `TreeGuardMemo.guard_eq`, `TreeGuardMemo.restore_answers_sound`.
- `ReplanCache.guarded_eq`, `after_landings_eq`, `wait_eq`, `packet_roundtrip`,
  and `restored_sound`.

The whole-plan equalities require only the internal `Memo.Sound` contract,
constructed empty and preserved by the proved planner and transport. They add
no store invariant, hash-collision axiom, callback oracle, or path-disjointness
premise. The concrete land callback's `ExtraThin` property is proved. Existing
statements and spec definitions are retained. The existing TCB assumption that
a capped child evaluates its captured pure inputs and transports its bytes
correctly is unchanged.

The final gate and timing record is `C27-R-replan-delta-evidence.json`. Timings
include complete plans and the private fork/packet transport. Peak RSS is the
maximum individual process, including fork-shared pages, not aggregate PSS.

Integration at905 passes native1016/default519, all four runtime suites, text0, TCB74/92 and7753 old theorem statements/173 Spec definitions unchanged. A separate integrated copy sample plans initially in15.973s and replans in11.654s, with identical responses and complete object/log bytes. The repeated full-plan795 control reports mismatches0, fresh change796 and2590 operations at or above1533723; peak5,160,780KiB. The integration does not replace the separately labeled890 paired timing record.

## Retaining preparation, follow-up at base 922

`TreeScene` retains the path index, the base's lenient live files, and the
base's tree-conflict paths. The head needs only the clean path index; its
lenient conflict analysis is not computed. Four entries are retained, keyed
by exact immutable directory-op arrays. Line and declaration data remain
current. A newly landed change with the same directory graph therefore reuses
these directory analyses.

`ReplanPrepared` parameterizes the original land/resolve pipeline over three
readers. Its `Good` contract requires exactly the original field-status,
undecided-conflict and P4 results. `TreeScene.readers_good` discharges the
contract from cache Sound, for every state. `ReplanViews.guarded_eq` and
`after_landings_eq` give the old complete Plan, including fresh allocation and
WAL actions. No new invariant, hash-collision, or footprint assumption is used.

The capped private child packet pins graph keys in the parent and sends only
analysis values. Unknown keys are dropped on restoration. Cached alignment
keys and pairs already in the captured parent are referenced by index, saving
serialization and decoding on subsequent attempts. Packet roundtrip and
restored Sound are proved. Standard axioms only; existing statements and Spec
definitions are unchanged.

The other exact refinements avoid file rendering during declaration-id touch
checks, reuse typed file lookups within field checks, compare unchanged Lean
file graphs before P4 rendering, and share base tree analysis. Equality checks
retain exact structural fallbacks. Retry and unavailable-base exits stay ahead
of view preparation; non-hot planning does not warm these caches.

Measurement uses the frozen production prefix794 and generated README/board
formatting requests described above. It is not a capture of the140–630s
incidents. Baseline922 includes915. All binary versions and paired timings are
kept distinct. The all-projection cache prototype was rejected for making cold
plans slower; the final design computes only each view's required projections.

Remaining work is measured, not assumed away: line validity, current candidate
construction and validation, and reports still run as required by the original
semantics. This change does not accept an allocated stale batch.

The matched922 ABBA result is9.8085→6.428s per replan (-34.47%), with total
B request24.483→21.1105s (-13.77%). Complete A/B replies, objects and log are
byte identical, with identical events after removing timestamps. Peak process
RSS is7,684,100→7,692,100KiB (+7.81MiB); this is the loaded-mode production
copy, not mapped-mode memory. Shared-machine timing is not labelled quiet.
The cached directory-analysis warm check is1ms. The role-aware cold plan also
improves: the first B plan12.060s against12.736s for its control.

Integrated936 is recorded separately: replan7.032s, B22.338s, peak7,686,212KiB,
with the same complete reply/store bytes. Its native driver replays actual
production object795 between attempts, preserves fresh allocation796 and
operation IDs>=1533723, and reports mismatches0 for raw and guarded Plans,
cache transport, and reference/new alignment controls. It reproduces the old
post-delta tree refusal rather than counting that refusal as a successful land.
Native1069 and default520 jobs pass. The8012 existing theorem statements and
173 Spec definitions are unchanged (meaning_exact=true, no approved changes);
the Mochid root theorem statement was checked separately and is unchanged.
All four required runtime suites pass, including the new refusal journal cases.
The additional workflow Mochi sections pass; its optional bridge was excluded
after stopping at the absent mogi binary. Text0, TCB74/92 and board check pass.
Full results are in the adjacent evidence JSON.

The new ReplanViewsLoaded wrapper preserves929's loaded status specialization
and proves equality of the whole result, including both cache components.
The integration also retains930's refusal journal and933's mapped-boot reuse.
The view-cache step landed as940. Its stale flag came from the concurrent
stamped-boot restoration938; main was verified to retain both fixes, and the
workspace refreshed to943 before final revalidation.

## Completed follow-up and rejected experiments

The accepted change is940, with915 retained. The final executable tree was
restored byte for byte to the943 integration (all685 Lean source files), and
rebuilt successfully in1071 native jobs. The rebuilt native differential driver
is byte identical to the936 driver that completed the actual795 comparison
with mismatches0. No experimental executable source is included in the closing
metadata update.

Two further proved refinements were tested and excluded. A first-wins P4 path
map gave943 ABBA6.9895→7.5005s (+7.31%) and did not improve the~0.94s P4 phase.
Sharing typed-field preparation between its three output passes left the
profile at~1.36s. Its exploratory ABBA8.133→7.949s overlapped local gates and
is not accepted speed evidence. With all own gates stopped, a control/new/control
check gave6.490/6.711/8.718s; the controls varied too much to establish a stable
win. Every arm preserved whole replies and stores. Both prototypes remain only
as local experiment artifacts and are not landed.

The accepted measured result remains the matched922 ABBA replan9.8085→6.428s
(-34.47%), request24.483→21.1105s (-13.77%), +7.81MiB peak process RSS. Directory
analysis on a retained graph takes1–2ms. Remaining request time includes current
candidate construction/validation, metadata line reads and reports; no claim is
made that a complete replan is a no-op. All accepted equality and transport
proofs retain the old complete Plan and standard axioms, without new external
state, hash or footprint assumptions.

The restored943 executable passes all four runtime suites again. Text0, TCB74/92,
and the closing workspace board check (249 items) pass. This closure changes
only the review, evidence and own board item and resolves onlyL940.
