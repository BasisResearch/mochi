import Mochi.Impl.LinesFlatten
import Mochi.Impl.TreeSnap
import Std.Data.String.ToNat

/-!
# Whole repositories: one tree plus line files

A repository is a Level A registry with two kinds of key:

* `treePath = []` holds the tree (`TreeK.treeKind`): which inodes exist and
  where they are;
* `fileKey f` holds the lines of file inode `f` (`Store.linesKind`). File
  content is keyed by inode, not by name, so a rename keeps a file's line
  history.

`RC` is the concrete snapshot at one key, and `RC.absAt` its abstraction to
the Level A view at that key. `absAt_empty`, `absAt_join` and `absAt_apply`
are the laws the store refinement uses.
-/

namespace Mochi.Impl

open Mochi.Impl.TreeK Mochi.Impl.LinesS

def treePath : Path := []

/-- The key holding file inode `f`'s lines. -/
def fileKey (f : Nat) : Path := ["f", toString f]

def repoKind : Path → Mochi.Kind
  | [] => treeKind
  | _ :: _ => Store.linesKind

def repoRegistry : Registry := ⟨repoKind⟩

def repoMerge : ∀ p, Merge (repoRegistry.kindOf p)
  | [] => treeMerge
  | _ :: _ => Store.linesMerge

theorem fileKey_ne_tree (f : Nat) : fileKey f ≠ treePath := List.cons_ne_nil _ _

theorem fileKey_inj {f g : Nat} (h : fileKey f = fileKey g) : f = g := by
  have h' : toString f = toString g := (List.cons.inj (List.cons.inj h).2).1
  exact Nat.repr_injective h'

/-- A concrete snapshot at one key. -/
inductive RC where
  | tree (s : TSnap)
  | lines (s : LSnap)

namespace RC

def asTree : RC → TSnap
  | tree s => s
  | lines _ => TSnap.empty

def asLines : RC → LSnap
  | lines s => s
  | tree _ => LSnap.empty

def empty : Path → RC
  | [] => tree TSnap.empty
  | _ :: _ => lines LSnap.empty

def absAt : (p : Path) → RC → (repoRegistry.kindOf p).View
  | [], r => r.asTree.abs
  | _ :: _, r => r.asLines.abs

def join : Path → RC → RC → RC
  | [], a, b => tree (a.asTree.join b.asTree)
  | _ :: _, a, b => lines (a.asLines.join b.asLines)

def apply : (p : Path) → List (repoRegistry.kindOf p).Op → RC → RC
  | [], l, a => tree (a.asTree.apply l)
  | _ :: _, l, a => lines (a.asLines.apply l)

theorem absAt_empty (p : Path) : absAt p (empty p) = (repoMerge p).empty := by
  cases p <;> rfl

theorem absAt_join (p : Path) (a b : RC) :
    absAt p (join p a b) = (repoMerge p).join (absAt p a) (absAt p b) := by
  cases p with
  | nil => exact TSnap.abs_join _ _
  | cons k ks => exact LSnap.abs_join _ _

theorem absAt_apply (p : Path) (l : List (repoRegistry.kindOf p).Op) (a : RC) :
    absAt p (apply p l a) = (repoMerge p).join (absAt p a) ((repoRegistry.kindOf p).render l) := by
  cases p with
  | nil => exact TSnap.abs_apply _ _
  | cons k ks => exact LSnap.abs_apply _ _

/-- The ops `l` are new to `r`, once each. -/
def Fresh : (p : Path) → List (repoRegistry.kindOf p).Op → RC → Prop
  | [], l, r => l.Nodup ∧ ∀ o ∈ l, o ∉ r.asTree.ops
  | _ :: _, l, r => l.Nodup ∧ ∀ o ∈ l, o ∉ r.asLines.ops

end RC
end Mochi.Impl
