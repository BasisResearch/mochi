import Mochi.Remote.Server

/-! Review-only admission policy. No daemon integration or old definition changes. -/
namespace Mochi.Remote.TreeAdmissionDesign
open Mochi Mochi.Impl

/-- A new policy, applied to the actual main tree before and after a candidate. -/
def allows (before after : TreeK.TSnap) : Bool :=
  !(TreeK.flatten before).isSome || (TreeK.flatten after).isSome

theorem allows_iff (before after : TreeK.TSnap) :
    allows before after = true ↔
      ((TreeK.flatten before).isSome = true → (TreeK.flatten after).isSome = true) := by
  unfold allows
  cases (TreeK.flatten before).isSome <;> cases (TreeK.flatten after).isSome <;> simp

def refusal : Plan :=
  ⟨none, [], .fail "refused: this landing would introduce a directory-tree conflict; refresh on current main and retry; nothing was changed\n"⟩

/-- Keep every old plan observation on the admitted inputs. -/
def check (before after : TreeK.TSnap) (old : Plan) : Plan :=
  if allows before after then old else refusal

theorem check_eq_old (before after : TreeK.TSnap) (old : Plan)
    (h : (TreeK.flatten before).isSome = true → (TreeK.flatten after).isSome = true) :
    check before after old = old := by
  simp only [check, (allows_iff before after).2 h, ↓reduceIte]

theorem check_rejects (before after : TreeK.TSnap) (old : Plan)
    (hb : (TreeK.flatten before).isSome = true)
    (ha : (TreeK.flatten after).isSome = false) :
    check before after old = refusal := by
  simp [check, allows, hb, ha]

theorem rejected_has_no_effects (before after : TreeK.TSnap) (old : Plan)
    (hb : (TreeK.flatten before).isSome = true)
    (ha : (TreeK.flatten after).isSome = false) :
    (check before after old).batch = none ∧ (check before after old).server = [] := by
  rw [check_rejects before after old hb ha]
  exact ⟨rfl, rfl⟩

theorem accepted_preserves_tree (before after : TreeK.TSnap)
    (h : allows before after = true) (hb : (TreeK.flatten before).isSome = true) :
    (TreeK.flatten after).isSome = true := (allows_iff before after).1 h hb

theorem broken_base_permitted (before after : TreeK.TSnap)
    (hb : (TreeK.flatten before).isSome = false) : allows before after = true := by
  simp [allows, hb]

theorem identical_tree_permitted (before after : TreeK.TSnap)
    (h : TreeK.flatten before = TreeK.flatten after) : allows before after = true := by
  unfold allows
  rw [h]
  cases (TreeK.flatten after).isSome <;> rfl

private def one : TreeK.TSnap := ⟨[⟨1, .mk .root "a" .file, []⟩]⟩
private def other : TreeK.TSnap := ⟨[⟨2, .mk .root "a" .file, []⟩]⟩
private def duplicate : TreeK.TSnap := ⟨one.ops ++ other.ops⟩
private def disjoint : TreeK.TSnap := ⟨one.ops ++ [⟨2, .mk .root "b" .file, []⟩]⟩
private def repair : TreeK.TSnap := ⟨duplicate.ops ++ [⟨3, .rm 2, [1, 2]⟩]⟩

#guard (TreeK.flatten one).isSome
#guard (TreeK.flatten other).isSome
#guard (TreeK.flatten duplicate).isNone
#guard !(allows one duplicate)
#guard allows one disjoint
#guard allows duplicate repair
#guard (TreeK.flatten repair).isSome
#guard allows duplicate duplicate
#guard allows one one

#print axioms allows_iff
#print axioms check_eq_old
#print axioms check_rejects
#print axioms rejected_has_no_effects
#print axioms accepted_preserves_tree
#print axioms broken_base_permitted
#print axioms identical_tree_permitted
end Mochi.Remote.TreeAdmissionDesign
