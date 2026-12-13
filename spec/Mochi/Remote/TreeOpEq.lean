import Mochi.Tree.Basic
namespace Mochi.Remote.TreeOpEq
open Mochi

def check (a b : Tree.Op) : Bool :=
  withPtrEq a b (fun _ =>
    a.id == b.id && decide (a.raw = b.raw) &&
      withPtrEq a.past b.past (fun _ => decide (a.past = b.past))
        (fun h => by rw [h]; exact decide_eq_true rfl))
    (fun h => by subst h; simp [withPtrEq])

theorem check_true (a b : Tree.Op) : check a b = true ↔ a = b := by
  cases a; cases b
  simp [check, withPtrEq, Tree.Op.mk.injEq, and_assoc]

def eqDecidable (a b : Tree.Op) : Decidable (a = b) :=
  if h : check a b = true then .isTrue ((check_true a b).1 h)
  else .isFalse (fun he => h ((check_true a b).2 he))

@[csimp] theorem op_eq_decidable : @Tree.instDecidableEqOp = @eqDecidable := by
  funext a b
  exact Subsingleton.elim _ _

#print axioms op_eq_decidable
end Mochi.Remote.TreeOpEq
