import Mochi.Remote.ResolveRefusal
import Mochi.Remote.ResolveSidesRd

/-! Resolve's reply/effect boundary, C27-R-resolve-effect.

The existing new-batch refusal theorem is unchanged. It composes through the
whole request policy below. Batchless plans, including retries, are instead
preserved by every policy. This is an equality, not a refusal guarantee:
a batchless refusal can still write workspace metadata and an event. The
executable whole-command witnesses are in tools/resolve_effect_counterexample.lean.
No unrestricted A or success-B claim is made here. -/
namespace Mochi.Remote.ResolveEffect
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot
open ResolveNoLoss (replyActs)

/-- The existing A cell for a new resolve batch also holds after the complete
loaded request policy, rather than only at its inner atomic guard. -/
theorem new_refusal_has_no_effect (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input)
    (before : Thunk (Except String FState)) (p : Plan) (batch : Crash.Batch)
    (acts : List Action) (hb : p.batch = some batch) (hp : p.reply = .acts acts)
    (n : Nat) (hx : ResolveAtomic.exitCode acts = some n) (hr : refusalCode n = true) :
    (ResolveSides.forReq (.agent (.resolve ids ws it rd j) inp) before p).batch = none
  ∧ (ResolveSides.forReq (.agent (.resolve ids ws it rd j) inp) before p).server = []
  ∧ NoEffect (replyActs (ResolveSides.forReq (.agent (.resolve ids ws it rd j) inp) before p)) := by
  rw [ResolveSides.forReq_failed ids ws it rd j inp before p batch hb
    (ResolveRefusal.failed_of_refusalCode hp hx hr)]
  exact ResolveRefusal.resolve_refusal_has_no_effect ids ws it rd j p batch acts hb hp n hx hr

/-- Batchless resolves pass through the entire loaded policy unchanged, even
when their exit is a refusal. No state or cache premise is required. -/
theorem batchless_forReq (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input)
    (before : Thunk (Except String FState)) (p : Plan) (hb : p.batch = none) :
    ResolveSides.forReq (.agent (.resolve ids ws it rd j) inp) before p = p := by
  simp [ResolveSides.forReq, ResolveAtomic.guard_no_batch _ _ hb,
    ResolveSeen.loadedCmd, hb, ResolveSides.addL]

/-- The loaded daemon's policy has the same batchless boundary. -/
theorem batchless_loaded (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : InputB)
    (before : Thunk (Except String FState)) (p : Plan) (hb : p.batch = none) :
    ResolveSides.addB (.agent (.resolve ids ws it rd j) inp) before
      (ResolveSeen.loaded (.agent (.resolve ids ws it rd j) inp) before
        (ResolveAtomic.guardB (.agent (.resolve ids ws it rd j) inp) p)) = p := by
  simp [ResolveAtomic.guardB, ResolveAtomic.guard_no_batch _ _ hb,
    ResolveSeen.loaded, ResolveSeen.loadedCmd, hb, ResolveSides.addB, ResolveSides.add]

/-- The mapped client/daemon policy preserves the same complete plan. This
covers the default path without assuming agreement just to simplify a guard. -/
theorem batchless_mapped (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : InputB)
    (before : Except String StoreRd) (p : Plan) (hb : p.batch = none) :
    ResolveSidesRd.addB (.agent (.resolve ids ws it rd j) inp) before
      (ResolveSeen.reads (.agent (.resolve ids ws it rd j) inp) before
        (ResolveAtomic.guardB (.agent (.resolve ids ws it rd j) inp) p)) = p := by
  simp [ResolveAtomic.guardB, ResolveAtomic.guard_no_batch _ _ hb,
    ResolveSeen.reads, hb, ResolveSidesRd.addB, ResolveSidesRd.add]

/-- In particular, batchlessness cannot discharge A: a retained write is an
effect under the family's existing definition. -/
theorem batchless_write_not_noEffect (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input)
    (before : Thunk (Except String FState)) (p : Plan) (hb : p.batch = none)
    (hw : writesOf (replyActs p) ≠ []) :
    ¬ NoEffect (replyActs (ResolveSides.forReq (.agent (.resolve ids ws it rd j) inp) before p)) := by
  rw [batchless_forReq ids ws it rd j inp before p hb]
  intro h
  exact hw h.2.1

#print axioms new_refusal_has_no_effect
#print axioms batchless_forReq
#print axioms batchless_loaded
#print axioms batchless_mapped
#print axioms batchless_write_not_noEffect
end Mochi.Remote.ResolveEffect
