# Effect-free refused resolve retries (A)

codex-s4p2, 2026-12-17. Lead approved this behavior fix after the executable
counterexample in change1824. B was separately approved by Kiran but follows
this change; successful replay reply semantics are deliberately retained here.

A new outer policy checks the complete resolve Plan, including recognized
retries with no batch. A refusing plan that still carries effects is replaced
by the existing pure refusal with the same exit code. In particular exit5
cannot bump the workspace base, clear reads or append a land_retry event.
The old inner guard, reference planner and all existing theorem statements
remain unchanged. Successful plans and existing effect-free errors retain
exactly their old batch, server actions and reply.

`Mochi.Remote.ResolveRefusalGuard.guard_refusal_no_effect` establishes the
whole-plan conclusion: no batch, NoEffect server and NoEffect reply, given
only a resolve command and a refusal exit. It has no batch-presence or loaded
state hypothesis. `guard_success`, `guard_effect_free`, `pair_success` and
`pair_effect_free` establish exact old-plan equality on the preserved paths.
`guard_idempotent` allows the policy at both planner and commit boundaries.

`Mochi.Remote.ResolveRefusalGuard.packed_eq` and `packedB_eq` establish the
same policy on byte-array child replies. Packed admission checks constructors
and exit codes without expanding workspace payloads. Successful/quiet packed
plans retain their original arrays. Main covers local loaded/array and mapped
readers. Mochid covers one-shot, loaded factories, memoized child plans,
in-process fallback and mapped packed replies before the commit lane.

The original31-check witness is retained as
`tools/resolve_effect_counterexample.lean`. The new permanent
`tools/fuzz/regress/resolve_refusal_retry.sh` runs its31-check guarded variant
and compiled JSON/text commands through local loaded/mapped and daemon
loaded/mapped child/in-process paths (12 routes). Its private history comes
from real core snapshots and an admitted ordinary land; a lost acknowledgement
keeps the old workspace base. It checks exact objects/log/event bytes and all
workspace file bytes with nonempty reads. No production writes are used.

Validation evidence is recorded in C27-R-resolve-refusal-outer-evidence.json.

Local gates are green: 11323 existing theorems and173 Spec definitions,
empty statement/Spec/approved/meaning deltas, meaning_exact true;20 standard
axiom lemmas; no_sorry_text0; TCB98 entries/129 files;31 pure checks,12 compiled
routes, zero mismatches; mandatory regressions25 pass/1 expected/0 failures.

**Not landed.** Checked integration's read-only head view hit the server time
cap after1801.740s (2026-12-17 02:48UTC; last observed head1825). The server
said nothing was written. No merge or landing was sent; the capped request
was not retried. A's spec sources remain byte-exact to their green gates.

Final publication route: fresh frontier/code head1839; actual merged-main Spec
is byte-exact to parent1839 (1076 source files). Independent green1836→1839
and untouched1839→guarded candidate both have empty exact statement/Spec/approved/
meaning deltas. The owned20-lemma sources are byte-exact to the first audit.
Final fuzz regressions: 28 passed, 1 still failing as expected, 0 failed;31 pure checks/12 compiled routes, zero mismatches.
This ordinary landing publishes no unchecked join and does not retry a cap.
