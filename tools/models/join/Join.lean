import Veil.Core.Tools.ModelChecker.TransitionSystem
namespace Join
structure State where
  current : List Nat
  saved : Option (List Nat)
  published : Bool
inductive Action where | verify | move | lose | publish
structure Input where
  value : Nat → Nat
  approved : Nat → Prop
  candidate : Nat

def Valid (i : Input) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, i.value p ≠ i.candidate →
    ∃ q ∈ ps, q ≠ p ∧ i.value q = i.candidate ∧ i.approved q

def machine : Veil.RelationalTransitionSystem Input State Action where
  assumptions _ := True
  init _ s := s.saved = none ∧ s.published = false
  tr i s a t := s.published = false ∧ match a with
    | .verify => Valid i s.current ∧ t = {s with saved := some s.current}
    | .move => ∃ ps, t = {s with current := ps}
    | .lose => t = {s with saved := none}
    | .publish => s.saved = some s.current ∧ t = {s with published := true}

theorem sound (i : Input) (s : State) (h : machine.reachable i s) :
    (∀ ps, s.saved = some ps → Valid i ps) ∧
    (s.published = true → Valid i s.current) := by
  induction h with
  | init s _ hi =>
    change s.saved = none ∧ s.published = false at hi
    simp [hi.1,hi.2]
  | step s t _ hn ih =>
    obtain ⟨a, ha⟩ := hn
    cases a <;> simp [machine] at ha ⊢ <;> grind
#print axioms sound
end Join
