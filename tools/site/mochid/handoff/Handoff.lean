import Veil.Core.Tools.Synthesizer.Soundness

/- Project the queue onto one arbitrary request. A release is observable
   even to a queued request. Queue order only matters for progress (TLC). -/
namespace Handoff

inductive Phase where
  | old | drain | copy | boot | rollback | new
  deriving DecidableEq
inductive Slot where
  | absent | queued | old | new | finished
  deriving DecidableEq
structure State where
  phase : Phase
  slot : Slot
  admitted : Bool
  replies : List Phase

inductive Step : State → State → Prop where
  | arrive (p) : Step ⟨p,.absent,false,[]⟩ ⟨p,.queued,true,[]⟩
  | takeOld : Step ⟨.old,.queued,true,[]⟩ ⟨.old,.old,true,[]⟩
  | takeNew : Step ⟨.new,.queued,true,[]⟩ ⟨.new,.new,true,[]⟩
  | replyOld (p a rs) : Step ⟨p,.old,a,rs⟩ ⟨p,.finished,a,.old :: rs⟩
  | replyNew (p a rs) : Step ⟨p,.new,a,rs⟩ ⟨p,.finished,a,.new :: rs⟩
  | stop (s a rs) : Step ⟨.old,s,a,rs⟩ ⟨.drain,s,a,rs⟩
  | drained (s a rs) (h : s ≠ Slot.old) : Step ⟨.drain,s,a,rs⟩ ⟨.copy,s,a,rs⟩
  | start (s a rs) : Step ⟨.copy,s,a,rs⟩ ⟨.boot,s,a,rs⟩
  | failed (s a rs) : Step ⟨.boot,s,a,rs⟩ ⟨.rollback,s,a,rs⟩
  | ready (p s a rs) (h : p = Phase.boot ∨ p = Phase.rollback) :
      Step ⟨p,s,a,rs⟩ ⟨.new,s,a,rs⟩

def system : Veil.RelationalTransitionSystem Unit State Unit where
  assumptions _ := True
  init _ s := s = ⟨.old,.absent,false,[]⟩
  tr _ s _ t := Step s t

def owned (_ : Unit) (s : State) : Prop :=
  (s.admitted = true ↔ s.slot ≠ .absent) ∧
  (if s.slot = .finished then s.replies = [.old] ∨ s.replies = [.new]
   else s.replies = []) ∧
  (s.slot = .old → s.phase = .old ∨ s.phase = .drain) ∧
  (s.slot = .new → s.phase = .new)

theorem conserved : system.Invariant owned := by
  apply Veil.RelationalTransitionSystem.invariant_of_inductive
  · intro _ s _ h
    change s = _ at h
    subst s
    simp [owned]
  · intro _ s _ t _ hs h
    change Step s t at h
    cases h <;> simp [owned] at * <;> grind

#print axioms conserved
end Handoff
