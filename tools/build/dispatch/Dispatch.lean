/- Coordinator projection. Keys and worker attempts are opaque within one build.
   Only verified, complete uploads enter staged. A failed build stops taking steps. -/
namespace Mochi.Build

abbrev Graph := Nat → Nat → Prop

structure State where
  live : Nat → Option Nat
  revoked : Nat → Nat → Prop
  staged : Nat → Nat → Prop
  visible : Nat → Option Nat

def empty : State := ⟨fun _ => none, fun _ _ => False, fun _ _ => False, fun _ => none⟩

def ready (g : Graph) (s : State) (k : Nat) :=
  ∀ j, g k j → s.visible j ≠ none

def put (f : Nat → Option Nat) (k : Nat) (v : Option Nat) :=
  fun j => if j = k then v else f j

inductive Step (g : Graph) (s : State) (k w : Nat) : State → Prop where
  | assign : s.live k = none → s.visible k = none → ¬s.revoked k w → ready g s k →
      Step g s k w {s with live := put s.live k (some w)}
  | lose : s.live k = some w →
      Step g s k w {s with
        live := put s.live k none,
        revoked := fun j v => (j = k ∧ v = w) ∨ s.revoked j v}
  | upload : Step g s k w {s with
        staged := fun j v => (j = k ∧ v = w) ∨ s.staged j v}
  | commit : s.live k = some w → s.staged k w →
      Step g s k w {s with live := put s.live k none, visible := put s.visible k (some w)}

def Sound (g : Graph) (s : State) :=
  ∀ k w, (s.live k = some w → s.visible k = none ∧ ¬s.revoked k w ∧ ready g s k) ∧
         (s.visible k = some w → s.staged k w ∧ ¬s.revoked k w ∧ ready g s k)

theorem initial (g : Graph) : Sound g empty := by simp [Sound, empty]

theorem preserves {g s k w t} (step : Step g s k w t) (h : Sound g s) :
    Sound g t ∧ ∀ j, s.visible j ≠ none → t.visible j = s.visible j := by
  have atKey := h k w
  constructor
  · intro j v
    have atJ := h j v
    cases step <;> simp only [put, ready] at * <;> grind
  · intro j
    cases step <;> simp only [put] <;> grind

end Mochi.Build
