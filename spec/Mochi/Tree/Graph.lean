import Mochi.Tree.Basic

/-!
# The Pijul-style representation of a tree

Every op on an inode `f` leaves a *candidate* for `f`'s place: `mk` and `mv`
an edge to `(parent, name)`, `rm` a tombstone. As in graggles, a candidate
is dead iff a later op on `f` saw it, so the alive candidates of `f` are its
ops that nobody acting on `f` has seen since.

(Pijul's `rm` kills the name edges it saw and leaves no candidate; deletion
conflicts then surface through the file's dead contents. With no contents in
this model, the tombstone candidate carries that deletion. On valid histories
the two give the same verdicts: `tools/tree_check.py --pijulrm`.)

The flattening reads one place per inode off the alive candidates and checks
each of Pijul's conflict classes:

- zombie file: an alive tombstone and an alive edge (a removal raced a move);
- parallel renames: alive edges to two different places (identical concurrent
  moves agree, so they are not a conflict);
- zombie directory: an alive edge into a directory with no alive edge (a
  `mk` or `mv` into a concurrently removed directory);
- duplicate names: two inodes with alive edges to the same place;
- cycles: a directory that reaches itself along alive edges (two directories
  concurrently moved into each other).
-/

namespace Mochi.Tree

structure Cand where
  inode : Inode
  target : Option Loc
  creator : Op

def cands (ops : List Op) : List Cand := ops.map fun o => ⟨o.inode, o.effect, o⟩

def Cand.dead (ops : List Op) (c : Cand) : Bool :=
  ops.any fun q => q.inode == c.inode && hb c.creator q

/-- `f` has an alive candidate with target `x`. -/
def Alive (ops : List Op) (f : Inode) (x : Option Loc) : Prop :=
  ∃ c ∈ cands ops, c.inode = f ∧ c.dead ops = false ∧ c.target = x

/-- Reachability along alive edges, child to parent. -/
inductive Reach (ops : List Op) : Inode → Inode → Prop
  | edge {f d : Inode} {n : Name} : Alive ops f (some (.inode d, n)) → Reach ops f d
  | trans {a b c : Inode} : Reach ops a b → Reach ops b c → Reach ops a c

/-- The candidate graph is clean and flattens to `t`. -/
def TreeDenotes (ops : List Op) (t : Tree) : Prop :=
  (∀ f l, Alive ops f none → ¬ Alive ops f (some l)) ∧
  (∀ f l₁ l₂, Alive ops f (some l₁) → Alive ops f (some l₂) → l₁ = l₂) ∧
  (∀ f l, t f = some l ↔ Alive ops f (some l)) ∧
  (∀ f d n, Alive ops f (some (.inode d, n)) → ∃ l, Alive ops d (some l)) ∧
  (∀ f g l, Alive ops f (some l) → Alive ops g (some l) → f = g) ∧
  (∀ f, ¬ Reach ops f f)

/-! ## Executable flattening, for tests -/

def aliveTargets (ops : List Op) (f : Inode) : List (Option Loc) :=
  (cands ops).filterMap fun c => if c.inode == f && !c.dead ops then some c.target else none

/-- One place per inode, or `none` on a zombie file or parallel renames. -/
def places (ops : List Op) : Option (List (Inode × Loc)) :=
  (support ops).foldr (fun f acc => acc.bind fun t =>
    let xs := aliveTargets ops f
    let ls := (xs.filterMap id).eraseDups
    if xs.contains none && !ls.isEmpty then none
    else match ls with
      | [] => some t
      | [l] => some ((f, l) :: t)
      | _ => none) (some [])

def treeFlatten (ops : List Op) : Option (List (Inode × Loc)) :=
  (places ops).bind fun t =>
    let zombieDir := t.any fun e => match e.2.1 with
      | .root => false
      | .inode d => !t.any (·.1 == d)
    let dup := t.any fun e => t.any fun e' => e.2 == e'.2 && e.1 != e'.1
    let cyc := t.any fun e => (List.range (t.length + 1)).any fun k => climb t (k + 1) (.inode e.1) == .inode e.1
    if zombieDir || dup || cyc then none else some t

end Mochi.Tree
