# Dirty-tree repairs must cover current main

Owner: codex-s4p2. Board: C27-R-tree-dup. Implements the lead's approval of proposal775. Deployment remains with the lead.

A batched land or resolve whose **encoded workspace base tree is unflattenable** must include every currently landed change in that base's self/ancestor context and produce a flattenable merged main after the whole batch. Copying current files into an old workspace does not supply context. Coverage comes from the selected base, never the candidate's new dependencies or an automatic merge. The exact all-main membership scan avoids a frontier shortcut or any new closure assumption.

`Remote/RepairGate.lean` wraps the existing planner. Batchless refusals, reads and recognized retries pass through byte-identically. A clean selected base delegates to deployed732. A dirty selected base checks coverage before replaying the candidate; an accepted result must flatten even when current main is already dirty. Missing selected snapshot/state or an invalid candidate store fails closed. Refusal removes the batch, server events and client actions before WAL. The error names the stale base, unseen changes and best-known current clashing paths, and says **Refresh to head and retry**. No old theorem statement or Spec definition changes.

All three server paths use the rule: one-shot, loaded parallel-planning daemon, and mapped daemon. `Foot/RepairGuarded.lean` proves the mapped planner equal to the loaded guarded reference using the existing pinned-read/store relation; its temporary state load remains inside the bounded write child. No loaded-state allocation is added to the mapped parent.

The serial commit lane counts answered main-moved refusals per workspace. A second or subsequent refusal explicitly says how many times the repair was refused because main moved beyond its base. Speculative attempts do not increment it, and a successful batched land or resolve clears it. This diagnostic is in memory for the daemon session, resets on restart, and works in loaded and mapped modes. One-shot service has no cross-process counter. It adds no persistent state, priority scheme, lock or scheduling change.

## Proofs and assumptions

- `covers_iff` and `covers_numbered_iff`: the Boolean scan is exactly full-main coverage by self plus strict ancestors. `current_head_covered` derives head coverage from the existing `FState.Inv.cover` invariant. `numbered_tree` and `current_head_tree` identify the snapshot selected by existing `baseOn`.
- `guard_eq_old` and `repair_eq_old`: an admitted whole Plan equals the old Plan, including ordered batch bytes, events, reply and client actions. `guard_clean_base`, `guard_no_batch`, `guard_unchecked` and `guardLazy_eq` preserve the other paths.
- `repair_sound`, `accepted_dirty_base` and `guardB_accepted_dirty`: accepted dirty-base repairs cover main and publish a loadable, flattenable merged post-state through existing `SnapT.after`.
- `stale_has_no_effects`, `partial_has_no_effects`, `unavailable_has_no_effects` and `unseen_refuses`: stale, partial and unavailable repairs cannot write. Existing `TreeGate.rejected_wait` places their batchless reply before WAL.
- `RepairParallel.rechecked_dirty_base`: generation revalidation rechecks coverage/post-flatten on the current pinned bundle, rather than carrying speculative coverage across a new landing. `fifo_eq_serial` instantiates existing parallel-plan/serial-commit equality for the stronger serial policy.
- `planRepaired_sound`, `opsRepaired_sound` and `opsPreparedRepaired_sound`: mapped and loaded policy references agree under the existing mapping and store invariants. `repeatNote_no_actions` keeps annotated refusals as failures.

No new axioms or admission assumptions are introduced. Standard `propext`, `Classical.choice`, `Quot.sound` only. Interpreting stored ancestor sets as the causal DAG uses the existing reachable-state invariant; mapped interpretation uses the existing pinned bytes/table agreement. Generation publication, I/O, physical resource caps and crash/filesystem assumptions remain at their existing TCB boundary. This does not prove preservation of user-intended contents: a resolver can deliberately overwrite or delete something in the context it has seen. The separate conflicted-file726 proposal is outside this policy.

## Validation

Fresh-head783 integrated build and all nine integration suites passed, including both default60-edit crash suites. The statement gate preserves7,066 existing theorem statements and173 Spec definitions, with `meaning_exact true`;30 kernel axiom reports (29 new lemmas plus the existing pre-WAL lemma) use only the three standard axioms. `no_sorry_text: 0 found`; TCB check74 entries/92 files. Concurrent head783 child-cap and bytecode fixes are preserved.

On shared aws-dev, the final native705 refusal took771ms including clashing-path diagnostics; the constructive current-head repair check took84ms. These are guard checks on an already loaded state, excluding old planning and initial load. The whole705 fixture peaked at2,465,572KiB (2.35GiB), took26s including load, and reported `mismatches 0`. It is not an incremental-memory figure. A much larger accepted rebuild may still pay the generic replay cost described in775; the positive15-move fixture is smaller than705's330,062-line-op batch.

The native705 test reads the exact saved production prefix704 plus the archived25,545,835-byte705 object and its original submit/land records. Base701 is dirty and excludes702/703/704, so the whole705 batch is refused. There is no batch, event or workspace action; the original state retains DroppedW's F801705 placement and the edited inode histories467433,568086,778955. Source objects/log hashes are unchanged.

A positive test uses that **same production prefix** with base704 and relocates the15 duplicate new699 inodes to unique names. The complete original plan is admitted byte-identically, its merged tree flattens, and all three edited file histories remain unchanged. This is a constructive policy fixture, not an attempt to reconstruct P7's intended merge automatically.

Small native tests also reject a covered partial repair and missing base/state, preserve batchless retry actions, and verify that adding an unseen landing invalidates previously complete coverage. HTTP tests exercise two stale refusals, an actual refresh to head, a successful full repair retaining the later child, and a clean conflict list in loaded, mapped and one-shot modes. Both daemons expose the second-refusal count. Ordinary clean-base resolves are covered by the existing remote suites and the699 regression replay.

Final measured outputs, gates, hashes and limitations are recorded in [the implementation evidence](C27-R-tree-dup-705-implementation-evidence.json). All production-copy inputs remain read-only; tests use isolated loopback servers. Shared aws-dev had7.4GB free, so workspace/test commands alone use `MOCHI_DISK_FLOOR=1G`; no production setting changes.


The refusal count survives a refresh that joins multiple heads, and claims/releases. The two-head HTTP regression first reproduced a lost count, then passed with the count retained after refresh and another movement of main. Only a successful batched land/resolve resets it.


## Integrated landing and counter regression

The policy landed as790 with a stale read of P5's784 refresh module, with no tree or file conflicts. The workspace actually refreshed to head794 before this follow-up. Head794's refresh, saved-read and child-cap changes are preserved. All14 build/gate steps and all nine integration suites passed again on794; all30 kernel axiom reports remain standard, existing statements/Spec definitions unchanged, `no_sorry_text 0`, TCB74 entries/92 files. The three policy/proof modules are byte-identical to the measured705 replay.

A focused regression caught that a refresh joining multiple heads had cleared the refusal counter. The correction resets it only after a successful batched land/resolve. A private two-head test now retains the count through refresh and a later movement of main; the third refusal reports count3. All30 HTTP commands pass across loaded, mapped and one-shot transports; both daemon modes retain the counter. The before-fix regression reproduced count1. This changes diagnostics only, with no priority or admission change.

The client also emitted a contradictory time-cap hint inside the790 JSON output because it scanned merged report text. The successful receipt and `.mochi/base=790` establish the actual result;790 was not retried. That client hint issue is recorded for a separate follow-up.
