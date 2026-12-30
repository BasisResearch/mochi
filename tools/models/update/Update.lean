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
inductive Phase where
  | waiting
  | stopped
  | running (required : Option Nat) (client : Nat)
  deriving DecidableEq

structure State where
  elapsed : Nat
  phase : Phase

inductive Event where
  | tick
  | reply (required : Option Nat) (available : Nat)

def advance (bound : Nat) (s : State) (e : Event) : State :=
  match s.phase with
  | .waiting =>
    match e with
    | .tick => ⟨s.elapsed + 1, if s.elapsed + 1 < bound then .waiting else .stopped⟩
    | .reply v c =>
      ⟨s.elapsed, if mayDispatch v c s.elapsed bound then .running v c else .stopped⟩
  | _ => s

def watchdog : Veil.RelationalTransitionSystem Nat State Event where
  assumptions budget := 0 < budget
  init _ s := s = ⟨0, .waiting⟩
  tr budget s e t := t = advance budget s e

def Allowed (bound : Nat) (s : State) : Prop :=
  match s.phase with
  | .waiting => s.elapsed < bound
  | .stopped => s.elapsed ≤ bound
  | .running v c => s.elapsed < bound ∧ ∃ p, v = some p ∧ p ≤ c

theorem boundedDispatch : watchdog.Invariant Allowed := by
  apply Veil.RelationalTransitionSystem.invariant_of_inductive
  · intro bound s hb hi
    change s = ⟨0, .waiting⟩ at hi
    subst s
    exact hb
  · intro bound s e t _ h ht
    change t = advance bound s e at ht
    subst t
    rcases s with ⟨n, _ | _ | ⟨v,c⟩⟩
    · change n < bound at h
      cases e with
      | tick =>
        by_cases h' : n + 1 < bound <;> simp [advance, h', Allowed] <;> omega
      | reply v c =>
        cases v with
        | none => simpa [advance, mayDispatch, Allowed] using Nat.le_of_lt h
        | some p =>
          by_cases hp : p ≤ c <;> simp [advance, mayDispatch, Allowed, h, hp] <;> omega
    · exact h
    · exact h

#print axioms boundedDispatch
end Update
