import Mochi.Remote.ResolveAtomic
import Mochi.Remote.ResolveNoLoss

/-! # A for `resolve`: the one cell the coverage table had excluded by name

C27-R-spec-family. `ACmd.refusalCommits` excludes `.resolve` from
`Impl.Agent.refusal_has_no_effect`, and the exclusion names C27-R-bug-audit's bug 3: a
failed resolve (exit 5) still commits its change, because `resolveExtra` decides the exit
AFTER `landChecked` has fixed the batch. 1176 fixed that in the transaction wrapper
(`ResolveAtomic.guard`) and deliberately left the reference planner unguarded, so the
exclusion was honest but the cell stayed empty for the path production actually runs.

This closes it there. `ResolveAtomic.failed_no_effects` already says the guarded plan has
no batch and no server action; what it does not say is the family's own conclusion, that
nothing in the REPLY reaches the store, the workspace or the event log either. Stated in
`NoEffect` so the cell reads the same as every other A cell, and tied to A's own
hypothesis shape (`refusalCode`) rather than to `failed`'s weaker one.

`ResolveAtomic.failed` is deliberately broader than `refusalCode`: it is "any exit but
`exitOk`", so it also refuses a resolve that would land FLAGGED, which is what the
refusal's own message means by "or flags open". So A's hypothesis implies the guard's. -/
namespace Mochi.Remote.ResolveRefusal
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Forge.Json
open Mochi.Remote.ResolveNoLoss (replyActs)

/-- A refusal exit is one of the exits the transaction guard calls failed. -/
theorem failed_of_refusalCode {p : Plan} {acts : List Action} (hp : p.reply = .acts acts)
    {n : Nat} (hx : ResolveAtomic.exitCode acts = some n) (hr : refusalCode n = true) :
    ResolveAtomic.failed p = true := by
  unfold ResolveAtomic.failed
  rw [hp]
  dsimp only
  rw [hx]
  simpa using refusalCode_not_ok hr

/-- **A, for `resolve`, at the guard production runs.** A resolve whose exit is a refusal
code commits nothing: no batch reaches the store, no event reaches the log, and the reply
it does send has no effect of its own. -/
theorem resolve_refusal_has_no_effect (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (p : Plan) (batch : Crash.Batch)
    (acts : List Action) (hb : p.batch = some batch) (hp : p.reply = .acts acts)
    (n : Nat) (hx : ResolveAtomic.exitCode acts = some n) (hr : refusalCode n = true) :
    (ResolveAtomic.guard (.resolve ids ws it rd j) p).batch = none
  ∧ (ResolveAtomic.guard (.resolve ids ws it rd j) p).server = []
  ∧ NoEffect (replyActs (ResolveAtomic.guard (.resolve ids ws it rd j) p)) := by
  have hf : ResolveAtomic.failed p = true := failed_of_refusalCode hp hx hr
  refine ⟨?_, ?_, ?_⟩
  · simp [ResolveAtomic.guard, hb, hf, ResolveAtomic.refusal]
  · simp [ResolveAtomic.guard, hb, hf, ResolveAtomic.refusal]
  · simp only [ResolveAtomic.guard, hb, hf, ↓reduceIte, ResolveAtomic.refusal, replyActs]
    refine noEffect_of_replyOnly ?_
    cases j <;> simp [replyOnly, outJ]

/-- **B, for `resolve`'s refusal.** The reply SAYS `committed: false`, and the claim
computed from the effect says the same thing: nothing appended, nothing written, nothing
removed. That is the reply/effect join the audit asked for, on this path.

B has no ✔ anywhere else in the coverage table because no SUCCESS reply carries a
`committed` field yet, and the field cannot go in through the `xj` hook. The refusal
replies have carried one since 1176, so this half needs no new field and no new policy --
only the observation that `claimOf`, which reads the action list, agrees with it. -/
theorem resolve_refusal_claims_nothing (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (p : Plan) (batch : Crash.Batch)
    (acts : List Action) (hb : p.batch = some batch) (hp : p.reply = .acts acts)
    (n : Nat) (hx : ResolveAtomic.exitCode acts = some n) (hr : refusalCode n = true) :
    (ResolveAtomic.guard (.resolve ids ws it rd j) p).reply =
        .acts [(if j then outJ (.obj [("ok", .bool false), ("error", .str (ResolveAtomic.message ws)),
          ("committed", .bool false), ("exit", .num n)]) else .err (ResolveAtomic.message ws)),
          .exit n]
      ∧ claimOf (replyActs (ResolveAtomic.guard (.resolve ids ws it rd j) p))
          = ⟨false, [], []⟩ := by
  have hf : ResolveAtomic.failed p = true := failed_of_refusalCode hp hx hr
  constructor
  · simp only [ResolveAtomic.guard, hb, hf, ↓reduceIte, ResolveAtomic.refusal, hp, hx,
      Option.getD_some]
  · simp only [ResolveAtomic.guard, hb, hf, ↓reduceIte, ResolveAtomic.refusal, replyActs]
    cases j <;> simp [claimOf, appendsOf, writesOf, rmtreesOf, outJ]

#print axioms failed_of_refusalCode
#print axioms resolve_refusal_has_no_effect
#print axioms resolve_refusal_claims_nothing
end Mochi.Remote.ResolveRefusal
