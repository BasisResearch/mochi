/-!
# Level A0: file kinds

A file kind says what an edit (`Op`) is and what a file looks like (`View`).
The view is computed from the *set* of ops that touch the file, so landing
order cannot matter (G5/T2): `render_perm` is a law every kind must prove.
Conflicts are part of `View`, never a failure (T1).
-/

namespace Mochi

abbrev ChangeId := Nat

/-- An atom (a line, an AST node, a declaration) is named by the change that
created it and an index inside that change, so names never collide. -/
structure AtomId where
  change : ChangeId
  idx : Nat
  deriving DecidableEq, Repr

structure Kind where
  Op : Type
  View : Type
  render : List Op → View
  /-- G5/T2: the view depends only on which ops there are. -/
  render_perm : ∀ {l₁ l₂ : List Op}, (∀ o, o ∈ l₁ ↔ o ∈ l₂) → render l₁ = render l₂
  /-- T4: an op is visible in a view, applied or inside a conflict. -/
  Reflected : View → Op → Prop
  conserve : ∀ (ops : List Op) (o : Op), o ∈ ops → Reflected (render ops) o
  /-- The view has no conflicts. -/
  Clean : View → Prop

end Mochi
