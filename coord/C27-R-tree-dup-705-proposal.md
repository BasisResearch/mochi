# 705: require a current causal base for a tree rebuild

**Historical proposal775, subsequently approved by the lead. Implementation and validation: [dirty-base repair guard](C27-R-tree-dup-705-implementation.md).** The deployed732 guard and all existing definitions/statements remain unchanged. Owner: codex-s4p2; board item: C27-R-tree-dup.

705 shows a limit of the deployed guard: when main already fails `TreeK.flatten`, the valid-main → valid-result rule permits a repair even if it destroys later children or hides their file edits. A correct snapshot of an old conflicted base is insufficient evidence for repairing current main.

## Proposed rule

For a land/resolve plan with an actual batch, let `C` be the causal context of the **workspace base used to generate its snapshot**, `M` the changes already landed on the current planning snapshot, and `post` the actual merged main after the complete batch. If the selected base's own tree does not flatten, require both:

```
M ⊆ C
TreeK.flatten(post.tree).isSome
```

For a numbered base b, `C = {b} ∪ ancestors(b)`. For a captured head frontier, use that frontier's causal context and retain the existing freshness check. Do not substitute the candidate's new dependencies or an automatically generated merge for the context the workspace actually selected. Copying current bytes into an old workspace does not supply that context.

Under the existing well-formed DAG/store invariant, coverage can be checked against current main's frontier instead of scanning every landed change: each frontier member must be b or an ancestor of b. Since a valid numbered base is itself on main, full coverage effectively requires it to be the current single head. A normal `workspace new --base head`/refresh joins multiple heads when needed. The frontier optimization needs a proof of equivalence to the full-coverage predicate; numeric change ordering is insufficient.

Retain the deployed732 policy for the other cases. In particular, ordinary stale-base line edits whose selected base tree is valid keep their old behavior. A previously invalid main does not excuse an accepted dirty-base rebuild from producing a valid result. The complete batch, including any preparatory changes, is the unit of admission.

Reject before WAL, with no batch, server events or client workspace writes. Report the stale repair base, unseen frontier/change IDs and best-known affected paths, and say to refresh onto current main. IDs/causality determine admission; ambiguous path strings are only diagnostics. If the base or post-state cannot be validated, fail closed for this selected repair rather than treating absence of state as permission.

Batchless old refusals, reads and idempotent retry replies pass through unchanged. The simple reference wrapper first obtains the old plan, then checks eligible batches. It tests coverage before replaying a large rejected batch. Moving the coverage check ahead of the expensive old planner is a separate optimization: it must preserve retry recognition and batchless outcomes and be proved equivalent to that reference wrapper. The proposal does not claim immediate cheap rejection of every old request.

All checks run on the pinned planning snapshot. Keep existing serial commit/generation validation; a new generation requires revalidation/replanning through this policy. A plan checked before an intervening landing cannot be committed on the strength of its old coverage test.

## What it would do to705

The saved objects establish:

| Fact | Consequence |
|---|---|
|705 selected base701; its tree was already conflicted|The stronger rule applies.|
|Current main is head704;701's context excludes702,703 and704|Coverage fails; refuse the entire batch.|
|705 contains1,462mk,1,477rm and330,062line ops on1,360keys|None of these operations or their events would be persisted.|
|702 created F801705 `DroppedW.lean` under parent487955;705 removes that parent but neither removes nor replaces this unseen child|Refusal leaves that parent/child placement untouched.|
|705 removes file inodes467433,568086,778955, written by702/703|Their edits remain on their existing live identities instead of being hidden by replacement files.|

The affected files are `spec/MmapCheck.lean` and `spec/Mochi/Hot/ItemsC.lean` (702), and `coord/tasks.json` (703). The existing valid-main guard would allow705 because its input main was already invalid. The proposed postcondition would also reject the actual705 result independently: its merged tree still does not flatten.

The two other recorded orphan children,707's `C27-S4-P1b.md` and `HeadCompact.lean`, arrived **after**705. This check cannot see future707 at705's commit. Refusing705 would leave the old parents in place rather than deleting them under those later children. After a successful fresh repair produces a valid main,732 also protects against a later stale child placement that would make it invalid again.

This is a refusal and a request for a genuine refresh, not an automatic reconstruction of a supposedly correct705. A resolver must refresh/materialize current main, review its conflicts including702/703, and prepare another repair. Causal coverage does not infer the right merged file contents.

## Cost and restrictions

A private native diagnostic on the saved production prefix704 and the persisted705 payload measured the following on shared aws-dev. It evaluates the predicates and replays the old batch in memory; **no new guard/refusal test has been implemented**. Inputs remain byte-identical and the diagnostic reports `mismatches 0`.

|Component|Measured cost|
|---|---:|
|Current frontier (20 calls)|1ms total (0.05ms mean)|
|Coverage via existing ancestor sets (100,000 alternating701/704 checks)|3ms total;50,000 true results|
|Selected invalid base701 tree check (20 calls)|959ms total (47.95ms mean)|
|Put/submit/land the actual25,545,835-byte705 payload|4651ms once|
|Merged post705 tree check (20 calls)|2906ms total (145.30ms mean)|

For the actual rejected705 case, coverage fails before a second candidate replay: expect roughly the measured48ms selected-base check plus tiny membership work **after whatever the old planner already costs**, not a fresh store load. For a covered dirty-base repair of similar size, a generic wrapper that replays the batch again would add about4.80s on this fixture; that is a component estimate using the actual bad705 batch, not a benchmark of an admitted corrected repair. Reusing a proved-equivalent planner post-state avoids that duplicate4.65s replay; the post-tree check remains. Normal batched resolves also need to identify whether their selected base is dirty, unless an existing snapshot check can be reused. No universal millisecond bound is claimed.

The fixture's initial load took21.836s and the entire diagnostic peaked at2,676,824KiB (2.55GiB). Neither is incremental guard cost. A duplicate replay allocates expanded state, so it is not a zero-memory check. Refusal diagnostics, a full corrected repair, production and mapped-reader costs have not been measured. Source/input hashes, outputs and limitations are in [the proposal evidence](C27-R-tree-dup-705-proposal-evidence.json).

The operational restriction is substantial: **any** new main landing, including an unrelated one, invalidates a dirty-base repair's causal coverage. A busy fleet may need a quiet commit window; the rule can starve a repair under continual writes. It also refuses a deliberate partial repair that leaves any tree conflict open. A repair that needs several capped batches would require a separately approved repair protocol. These are explicit acceptance changes for the lead to decide.

The loaded-state implementation can reuse the existing ancestor sets and current frontier; it needs no global index rebuild or extra commit-lane lock. It adds a selected-base tree check and, for a covered dirty base, validates the full candidate post-tree. Reuse the post-state already computed by planning when available; a generic wrapper may have to replay the batch again. In the mapped daemon, use proved mapped context/tree readers or the existing capped write-child fallback. This proposal does not add an unbounded parent load or change P3's boot work.

## Proof boundary and review tests

Required proofs, not yet written:

1. The optimized coverage check equals `M ⊆ C` under the existing store/DAG invariant; the context is the one actually used by the old snapshot generator.
2. An admitted complete Plan equals the old Plan, including ordered batch bytes, server events, reply and client actions. This is conditional equality; acceptance intentionally changes.
3. A refusal has no batch/events/client writes and takes the pre-WAL reply branch.
4. An accepted dirty-base rebuild covers all changes landed before its commit and produces a flattenable merged main; pinned-bundle/generation validation preserves those facts with parallel planning.
5. Batchless old outcomes remain identical; any earlier preflight optimization preserves them too.

There is no claim that every user-intended edit survives: a resolver can deliberately remove a file or overwrite content it has seen. A separate preservation/acknowledgement specification is needed for a stronger content claim. Nor is this a general rule for recreating one conflicted file from an otherwise valid tree:726's concurrent board-edit drop is a separate extension requiring review.

Before any gate landing: exact705 replay must refuse without changing the three pre-existing file edits or F801705; a repair from an up-to-date conflicted head must pass only if its post-tree flattens; unrelated stale valid-tree edits and old retries/refusals must retain behavior; an intervening landing must invalidate coverage; partial repairs must refuse. Check the later707 scenario separately rather than pretending it was present before705.

A less restrictive future policy could inspect removed parents, their current children and unseen writers on replaced file keys. It must include parent/child edges, not merely paths of files present in the old checkout. That needs its own preservation specification and proof; it is not silently included here.
