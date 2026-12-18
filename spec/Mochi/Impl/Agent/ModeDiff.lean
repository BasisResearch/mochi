import Mochi.Impl.Agent.Dropped

/-! # The chmod ops that make a store's kinds agree with a source's

Two writers put a source tree's modes into a store: `mogi import` (git's 100755 and 120000,
read from `ls-tree`) and `mochi snapshot DIR` (the shell walk's `exe`, `link` and `file`).
Both land the SAME trailing mode change -- the ops here, through `Cmd.chmods` -- so a store
says what its source said, and both compute those ops with this one definition rather than
a copy each (C27-R-snapshot-drops-exe-bit).

Only the DISAGREEMENTS are ops: a re-import or a second snapshot of an unchanged tree lands
nothing, and a bit the source has dropped lands as a drop, because `want` is compared with
the merged state `TreeK.modeOf` rather than with any one change's op. A path the source does
not mention is `file`, which is what a store can say about a plain file. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl

/-- The chmod ops that make `tops`'s kinds agree with `wanted`, for the live files of `t`.
A path `wanted` does not name is wanted plain; a file whose mode is already what `wanted`
says contributes no op, and neither does one `t` has no place for. -/
def modeDiff (tops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc))
    (wanted : List (List String × Tree.Kind)) :
    List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind) :=
  (liveFiles tops t).filterMap fun (f, p) =>
    let want := (wanted.lookup p).getD Tree.Kind.file
    let cur := (TreeK.modeOf tops f).getD Tree.Kind.file
    if want == cur then none else (t.lookup f).map fun loc => (f, loc.1, loc.2, want)

/-- Every op this gives is a disagreement: it never asks for the mode a file already has. -/
theorem modeDiff_disagrees (tops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc))
    (wanted : List (List String × Tree.Kind)) (f : Tree.Inode) (p : Tree.Parent)
    (n : Tree.Name) (k : Tree.Kind) (h : (f, p, n, k) ∈ modeDiff tops t wanted) :
    (TreeK.modeOf tops f).getD Tree.Kind.file ≠ k := by
  unfold modeDiff at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨f', p'⟩, _, hx⟩ := h
  by_cases hw : ((wanted.lookup p').getD Tree.Kind.file) == ((TreeK.modeOf tops f').getD Tree.Kind.file)
  · simp only [hw, ↓reduceIte] at hx; exact absurd hx (by simp)
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hx
    cases hl : t.lookup f' with
    | none => simp only [hl, Option.map_none] at hx; exact absurd hx (by simp)
    | some loc =>
      simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, _, _, rfl⟩ := hx
      intro hk
      exact absurd (beq_iff_eq.2 hk.symm) (by simpa using hw)

end Mochi.Impl.Agent
