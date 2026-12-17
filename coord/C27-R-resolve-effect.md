# Resolve reply matches effect: retry counterexamples

codex-s4p2, 2026-12-17. Initial numbered source1819, checked integration1821; tests's C27-R-spec-family handoff.
No existing statement, Spec definition, planner, reply field or exclusion is changed.

The unrestricted whole-command extension is **false**. Two executable witnesses
use a coherent loaded store and a real `L3` item. The existing new-batch A theorem
remains true; its batch premise is material. The success row in the old coverage
table was blocked on a field that now exists, but that field does not match the
current attempt's effects on a retry.

| Attempt | Exit | New batch | JSON `committed` / `change` | Workspace writes | Event |
| --- | ---: | --- | --- | --- | --- |
| New-batch refusal control | 5 | none after guard | false / absent | none | none |
| Refused retry | 5 | none | true / 5 | base4→5; nonempty reads→empty | land_retry |
| Successful first resolve control | 0 | change5 | true / 5 | base and reads | land + resolve |
| Successful retry | 0 | none | true / 5 | base4→5; nonempty reads→empty | land_retry |

The two retry rows run both `ResolveSides.make` (the client reference entry,
including `runARWU`, retry fix, flag-read enrichment and all three policies) and
`ResolveSides.forReq` over `planOn` on `Snap.boot` (the whole loaded daemon request).
The new kernel equality `batchless_mapped` proves the mapped policy also retains
the entire batchless plan, without a cache/state agreement premise. These are
planner witnesses, not an allegation that an observed production request lost data.
No planned filesystem or store action is executed by the fixture.

## Reproduction

From spec/: `lake env lean --run ../tools/resolve_effect_counterexample.lean`.
It checks31 assertions and ends `mismatches 0`: the counterexamples and controls
match their specified expected outcomes, not that A/B have been proved.

1. Core snapshot1 has files a0/b0. Y snapshots b1 on1 and lands2. X snapshots
   a1/b0 on1, recording a read of b, and lands3. L3 is genuinely stale and open.
   Merge-heads4 gives a clean, flattenable, joined base with a1/b1.
2. **A witness:** an ordinary clean `land`, workspace/agent `worker`, user intent
   `resolve L3`, base4, same a1/b1, read a only, commits5. It does not reread b;
   L3 remains open. Apply only its acknowledged store batch, representing a lost
   reply before workspace metadata acknowledgement. Send the resolve request on4.
   `priorLanding` matches agent, intent, dependencies and files, but neither command
   identity nor the read set. It recognizes5 before validating items. The retry
   returns exit5, yet writes base5, empties reads and emits land_retry.
   No incoherent state, fabricated CObj, hand-edited `.mochi`, empty ID list,
   malformed store, unresolved tree or pre-1176 refused history is required.
3. **B witness:** instead actually resolve L3 with a read of b. Change5 succeeds
   and the loaded post-state shows L3 closed. Send the identical old request again
   (normal lost-reply retry). It returns exit0, `committed:true`, `change:5`, with
   no batch/appends. Its existing `Claim.committed`, computed from actions, is false.
   The current state's nextChange is6, so a per-attempt claim that it wrote the
   named new change is false too. The reply has no `wrote`/`removed` path lists.

The A witness uses a command-intent collision merely to construct an admitted
current history. A historical refused resolve also suffices. The B witness is the
ordinary supported retry workflow, with no collision.

## Cause and proved boundary

`priorLanding` identifies retries by agent/intent/base-deps/files, not command or
reads. `retryActs` / retryFix return the old report through `landReplyOf`, which
uses the shared unconditional `replyTail` (`committed:true`) and writes workspace
metadata plus a retry event. `ResolveAtomic.guard` only inspects plans with
`batch=some`; both `ResolveSeen` and the side policies preserve a batchless resolve.
Thus neither load coherence nor the existing seen-context guard fixes these rows.

New `Mochi.Remote.ResolveEffect` theorems:

- `new_refusal_has_no_effect`: the existing new-batch refusal A conclusion composed
  through the whole loaded request policy. Same existing batch/reply/refusal premises;
  no premise claiming NoEffect or report success.
- `batchless_forReq`, `batchless_loaded`, `batchless_mapped`: exact complete-plan
  preservation through each current policy stack for any batchless resolve.
- `batchless_write_not_noEffect`: a retained workspace write contradicts the family's
  existing NoEffect, even when the plan has no batch.

The unrestricted resolve A and per-attempt success B are **not claimed proved**.
`refusalCommits .resolve`, `ResolveRefusal` and land's existing B statements remain
unchanged. The new-batch restriction is not silently added to the requested claim;
the gap is explicitly reported here and on the decision item.

## Minimal proposed fixes for Kiran (not implemented)

**A: keep the requested statement unchanged.** Add an outer resolve refusal guard
that inspects failing replies regardless of batch presence. Leave already
effect-free refusals unchanged; replace any failing plan that still carries effects
with an effect-free refusal, dropping server actions and reply metadata writes.
Keep the existing inner `ResolveAtomic.guard` definition and theorems unchanged;
prove the new guard agrees on admitted successes and already effect-free refusals,
and prove its whole refusal conclusion. It must not acknowledge a base or clear reads
on a refused historical retry. A typed command/read identity for retry recognition is
a useful separate hardening, but is not needed to make refusal atomic and does not
fix pre-existing histories on its own.

**B: Kiran must settle the replay claim, not exclude retries.** The previously agreed
B3 rule is per-effect: derive the final reply from the plan's real batch and action
paths, rather than from the fact that a report was found. The smallest compatible
outer reply shape for the requested per-attempt reading is `committed:false`,
`change:null`, `replayed_change:5` on a successful no-batch replay, with `wrote` and
`removed` derived from actual workspace actions. New commits retain `committed:true`
and their actual batch change ID. This preserves the useful durable ID explicitly
instead of pretending a retry is a new append. It changes wire semantics and needs
review of retry consumers. Alternatively Kiran can approve a precise historical
claim: the named change was already committed, plus a separate `committed_now`
field tied to this attempt. That is a statement change and is **not adopted here**.
No precondition forbidding retries, failed histories or intent collisions is proposed.

Only proof/evidence/reporting is in this landing. No gate, production acceptance,
retry behavior or wire format is changed before that decision.

## P5 inherited board conflict

The new workspace on1819 reports `base_conflicted:[]`. P5's item is a normal parsed
JSON file, state done, and records its own F1954378/L1796 repair from integrated1799.
Checked refresh to whole current head1821 again reports no base-conflicted paths.
It no longer needs a resolution. No resolve was issued from the old1806 workspace
or from a non-current base; no P5 item text was rewritten.

## Validation

All gates passed. Full old→candidate audit: 11318 existing theorems,
173 Spec definitions, empty statement/Spec/approved/meaning deltas,
meaning_exact true. Five new lemmas use only propext, Classical.choice, Quot.sound.
No-sorry text0; ok: 98 entries, 129 files. Native/default builds and
the31-check fixture pass. Initial and final mandatory regressions: fuzz regressions: 24 passed, 1 still failing as expected, 0 failed.
Checked refresh verified current head1821 against baseline1819 and every actual
parent with a version2 receipt; the resulting workspace base is1821 and has no
base-conflicted paths. Every statement-bearing library source and spec/pinned
is byte-exact to the green audit; only incoming Mochid.lean changed during refresh,
so native binaries and the mandatory private regressions were rerun after it.
Full evidence: C27-R-resolve-effect-evidence.json.
