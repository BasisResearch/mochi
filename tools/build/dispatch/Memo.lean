import Veil.Core.Tools.Synthesizer.Soundness

namespace Mochi.Build.Memo

-- A reference held by an attempt and a resident table entry have the
-- same semantics. Evicting the latter need not invalidate the former.
abbrev Entries := Nat → Nat → Prop
def Valid (eval : Nat → Nat) (s : Entries) :=
  ∀ k b, s k b → b = eval k

inductive Step (eval : Nat → Nat) (s : Entries) (k b : Nat) : Entries → Prop where
  | fill : b = eval k → Step eval s k b (fun j v => (j = k ∧ v = b) ∨ s j v)
  | discard (t : Entries) : (∀ j v, t j v → s j v) → Step eval s k b t

def memo : Veil.RelationalTransitionSystem (Nat → Nat) Entries (Nat × Nat) where
  assumptions := fun _ => True
  init := fun _ s => ∀ j v, ¬ s j v
  tr := fun eval s a t => Step eval s a.1 a.2 t

theorem exactReads : memo.Invariant Valid := by
  apply Veil.RelationalTransitionSystem.invariant_of_inductive
  · intro eval s _ empty j v h
    exact False.elim (empty j v h)
  · intro eval s a t _ good step j v h
    change Step eval s a.1 a.2 t at step
    cases step with
    | fill ok =>
      rcases h with ⟨rfl, rfl⟩ | old
      · exact ok
      · exact good _ _ old
    | discard _ sub => exact good _ _ (sub _ _ h)

#print axioms exactReads
end Mochi.Build.Memo

