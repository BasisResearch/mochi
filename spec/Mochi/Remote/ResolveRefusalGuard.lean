import Mochi.Remote.ResolveEffect
import Mochi.Remote.PlanReplyB

/-! The outer refusal policy. Existing reference planners and the inner atomic
policy remain unchanged. Only effectful resolve refusals are replaced; all
successes and already effect-free errors retain the exact original plan. -/
namespace Mochi.Remote.ResolveRefusalGuard
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast
open ResolveNoLoss (replyActs)

def quiet : Action → Bool
  | .append .. | .write .. | .appendAfter .. | .rmtree .. => false
  | _ => true

theorem quiet_iff (acts : List Action) : acts.all quiet = true ↔ NoEffect acts := by
  simp only [List.all_eq_true, NoEffect, appendsOf, writesOf, rmtreesOf, eventsOf,
    List.filterMap_eq_nil_iff]
  constructor
  · intro h
    exact ⟨fun a ha => by have := h a ha; cases a <;> simp_all [quiet],
      fun a ha => by have := h a ha; cases a <;> simp_all [quiet],
      fun a ha => by have := h a ha; cases a <;> simp_all [quiet],
      fun a ha => by have := h a ha; cases a <;> simp_all [quiet]⟩
  · rintro ⟨ha, hw, hr, he⟩ a hm
    have := ha a hm
    have := hw a hm
    have := hr a hm
    have := he a hm
    cases a <;> simp_all [quiet]

def clean (p : Plan) : Bool :=
  p.batch.isNone && p.server.all quiet && (replyActs p).all quiet

theorem clean_iff (p : Plan) : clean p = true ↔
    p.batch = none ∧ NoEffect p.server ∧ NoEffect (replyActs p) := by
  simp only [clean, Bool.and_eq_true, quiet_iff, Option.isNone_iff_eq_none, and_assoc]

def refusing (p : Plan) : Bool :=
  match p.reply with
  | .acts a => (ResolveAtomic.exitCode a).any refusalCode
  | _ => false

def guard (cmd : ACmd) (p : Plan) : Plan :=
  match cmd with
  | .resolve _ ws _ _ j =>
    if refusing p && !clean p then
      ResolveAtomic.refusal j ws
        ((match p.reply with | .acts a => ResolveAtomic.exitCode a | _ => none).getD exitUnresolved)
    else p
  | _ => p

theorem guard_not_refusing (cmd : ACmd) (p : Plan) (h : refusing p = false) :
    guard cmd p = p := by cases cmd <;> simp [guard, h]

theorem guard_clean (cmd : ACmd) (p : Plan) (h : clean p = true) :
    guard cmd p = p := by cases cmd <;> simp [guard, h]

theorem guard_other (cmd : ACmd) (p : Plan)
    (h : ∀ ids ws it rd j, cmd ≠ .resolve ids ws it rd j) : guard cmd p = p := by
  cases cmd <;> try rfl
  exact False.elim (h _ _ _ _ _ rfl)

/-- Every non-refusal exit, including success and flagged success, is preserved
without assuming anything about the state or the plan's effects. -/
theorem guard_success (cmd : ACmd) (p : Plan) (acts : List Action)
    (hp : p.reply = .acts acts) (n : Nat)
    (hx : ResolveAtomic.exitCode acts = some n) (hn : refusalCode n = false) :
    guard cmd p = p := by
  apply guard_not_refusing
  simp [refusing, hp, hx, hn]

theorem guard_effect_free (cmd : ACmd) (p : Plan)
    (hb : p.batch = none) (hs : NoEffect p.server) (hr : NoEffect (replyActs p)) :
    guard cmd p = p := guard_clean cmd p ((clean_iff p).2 ⟨hb, hs, hr⟩)

theorem refusal_clean (j : Bool) (ws : String) (n : Nat) :
    clean (ResolveAtomic.refusal j ws n) = true := by
  cases j <;> rfl

/-- A whole-plan A, with no batch-presence or load hypothesis. -/
theorem guard_refusal_no_effect (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (p : Plan) (acts : List Action)
    (hp : p.reply = .acts acts) (n : Nat)
    (hx : ResolveAtomic.exitCode acts = some n) (hr : refusalCode n = true) :
    (guard (.resolve ids ws it rd j) p).batch = none ∧
    NoEffect (guard (.resolve ids ws it rd j) p).server ∧
    NoEffect (replyActs (guard (.resolve ids ws it rd j) p)) := by
  apply (clean_iff _).1
  have hf : refusing p = true := by simp [refusing, hp, hx, hr]
  by_cases hc : clean p = true
  · rw [guard_clean _ _ hc]; exact hc
  · have hc' : clean p = false := by simpa using hc
    simp only [guard, hf, hc', Bool.not_false, Bool.and_self, ↓reduceIte]
    exact refusal_clean _ _ _

theorem guard_idempotent (cmd : ACmd) (p : Plan) : guard cmd (guard cmd p) = guard cmd p := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    by_cases h : (refusing p && !clean p) = true
    · have he : guard (.resolve ids ws it rd j) p = ResolveAtomic.refusal j ws
          ((match p.reply with | .acts a => ResolveAtomic.exitCode a | _ => none).getD exitUnresolved) := by
        simp [guard, h]
      rw [he]
      exact guard_clean _ _ (refusal_clean _ _ _)
    · have he : guard (.resolve ids ws it rd j) p = p := by
        simp [guard, h]
      rw [he]
      exact he

def guardReq (req : Req) (p : Plan) : Plan :=
  match req with | .agent cmd _ => guard cmd p | _ => p

def guardB (req : ReqB) (p : Plan) : Plan :=
  match req with
  | .agent cmd _ | .other (.agent cmd _) => guard cmd p
  | _ => p

/-- The loaded local store callback's complete batch/action pair. -/
def pair (cmd : ACmd) (q : Option Crash.Batch × List Action) : Option Crash.Batch × List Action :=
  let p := guard cmd ⟨q.1, [], .acts q.2⟩
  (p.batch, replyActs p)

theorem pair_success (cmd : ACmd) (q : Option Crash.Batch × List Action)
    (n : Nat) (hx : ResolveAtomic.exitCode q.2 = some n) (hn : refusalCode n = false) :
    pair cmd q = q := by
  unfold pair
  rw [guard_success cmd _ q.2 rfl n hx hn]
  cases q; rfl

theorem pair_effect_free (cmd : ACmd) (q : Option Crash.Batch × List Action)
    (hb : q.1 = none) (ha : NoEffect q.2) : pair cmd q = q := by
  unfold pair
  rw [guard_effect_free cmd (⟨q.1, [], .acts q.2⟩ : Plan) hb
    (by simp [NoEffect,appendsOf,writesOf,rmtreesOf,eventsOf]) ha]
  cases q; rfl

#print axioms quiet_iff
#print axioms clean_iff
#print axioms guard_success
#print axioms guard_effect_free
#print axioms guard_refusal_no_effect
#print axioms guard_idempotent
#print axioms pair_success
#print axioms pair_effect_free
end Mochi.Remote.ResolveRefusalGuard
