import Veil.Core.Tools.Synthesizer.Soundness
import Dispatch

namespace Mochi.Build.Handoff

structure Phase where
  dispatch : State
  returned : Nat → Nat → Prop

inductive Move (g : Graph) (s : Phase) (k w : Nat) : Phase → Prop where
  | finish : Move g s k w {s with
      returned := fun j v => (j = k ∧ v = w) ∨ s.returned j v}
  | advance {t} : Step g s.dispatch k w t →
      (∀ j v, t.staged j v → s.dispatch.staged j v ∨ s.returned j v) →
      Move g s k w {s with dispatch := t}

def protocol : Veil.RelationalTransitionSystem Graph Phase (Nat × Nat) where
  assumptions := fun _ => True
  init := fun _ s => s.dispatch = empty ∧ ∀ j v, ¬s.returned j v
  tr := fun g s a t => Move g s a.1 a.2 t

def Valid (g : Graph) (s : Phase) :=
  Sound g s.dispatch ∧ ∀ k w, s.dispatch.staged k w → s.returned k w

theorem publication : protocol.Invariant Valid := by
  apply Veil.RelationalTransitionSystem.invariant_of_inductive
  · intro g s _ init
    change s.dispatch = empty ∧ _ at init
    unfold Valid
    rw [init.1]
    exact ⟨initial g, fun _ _ h => False.elim h⟩
  · intro g s a t _ valid step
    change Move g s a.1 a.2 t at step
    cases step with
    | finish => exact ⟨valid.1, fun j v h => Or.inr (valid.2 j v h)⟩
    | advance step staged =>
      refine ⟨(preserves step valid.1).1, ?_⟩
      intro j v h
      exact (staged j v h).elim (valid.2 j v) id

#print axioms publication
end Mochi.Build.Handoff
