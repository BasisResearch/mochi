import Veil.Core.Tools.Synthesizer.Soundness
import Mochi.Shell.Upgrade

namespace Update
open Mochi.Shell.Upgrade

structure Offer where
  build : Nat
  verified : Bool

/-- A failed check, interruption before rename, or a superseded offer stutters. -/
def publish (current : Nat) (o : Offer) :=
  if canPublish current o.build o.verified then o.build else current

def machine : Veil.RelationalTransitionSystem Nat Nat Offer where
  assumptions _ := True
  init first installed := installed = first
  tr _ s o t := t = publish s o

def Safe (first s : Nat) : Prop :=
  first ≤ s ∧ ∀ o, s ≤ publish s o ∧
    (publish s o ≠ s ↔ o.verified = true ∧ s < o.build) ∧
    (o.verified = true → o.build ≤ publish s o)

theorem step (s : Nat) : ∀ o, s ≤ publish s o ∧
    (publish s o ≠ s ↔ o.verified = true ∧ s < o.build) ∧
    (o.verified = true → o.build ≤ publish s o) := by
  rintro ⟨b, v⟩
  cases v <;> simp [publish, canPublish]
  split <;> omega

theorem noRollback : machine.Invariant Safe := by
  apply Veil.RelationalTransitionSystem.invariant_of_inductive
  · intro first s _ h
    change s = first at h
    exact ⟨Nat.le_of_eq h.symm, step _⟩
  · intro first s o t _ h hstep
    change t = publish s o at hstep
    subst t
    exact ⟨Nat.le_trans h.1 (step s o).1, step _⟩

#print axioms noRollback
end Update
