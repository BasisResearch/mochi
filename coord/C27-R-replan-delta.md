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
