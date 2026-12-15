import Mochi.Foot.FlatBootReuse
import Mochi.Foot.StatusBasisRd

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem readLinesA_fileLinesARd (R : Rd) (r : FRC) :
    readLinesA R r = fileLinesARd R r := by
  simp only [readLinesA,fileLinesARd_eq_functional,fileLinesFunctional,
    readFlat_eq_functional,readFlatFunctional]

theorem readFilesRows_basis {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (n : Nat) (rows : FlatBootReuse.Rows) (t : List (Tree.Inode × Tree.Loc))
    (hf : TreeK.flatten ⟨(readSnap R n treePath).treeOps.toList⟩ = some t)
    (hp : rows.map (fun r => (r.1,r.2.1)) = liveFiles (readSnap R n treePath).treeOps.toList t)
    (hi : ∀ r ∈ rows, flatFileRd R n r.1 = r.2.2) :
    readFilesRows rows R = basisRd R n := by
  rw [readFilesRows_eq I hR n rows t hf hp hi,readFilesKeyB_eq I hR]
  simp only [readFilesB,basisRd,viewFilesRd,readLinesA_fileLinesARd]
  rfl

theorem canonical_basis {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (n : Nat) (hn : FlatBootReuse.canonical R n ≠ []) :
    readFilesRows (FlatBootReuse.canonical R n) R = basisRd R n := by
  cases hf : TreeK.flatten ⟨(readSnap R n treePath).treeOps.toList⟩ with
  | none =>
    exact False.elim (hn (by simp [FlatBootReuse.canonical,flatRowsAt,flatSavedAt,hf]))
  | some t =>
    apply readFilesRows_basis I hR n _ t hf
    · simp only [FlatBootReuse.canonical,flatRowsAt_files]
      simp only [flatSavedAt,hf]
    · exact flatRowsAt_ids R n _

/-- Empty saved rows do not distinguish an empty tree from a conflicted one.
Keep the original reader for that case, for cache misses and other bases. -/
def basisSaved (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (R : Rd) (n : Nat) :
    Option WorkspaceB :=
  match old with
  | some (c,rows) => if c = n ∧ rows ≠ [] then readFilesRows rows R else basisTab tab R n
  | none => basisTab tab R n

theorem basisSaved_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (old : Option FlatBootReuse.SavedRows) (tab : Option TabI) (ht : TabIFor st tab) (n : Nat)
    (ho : ∀ c rows, old = some (c,rows) → c = n → rows = FlatBootReuse.canonical R n) :
    basisSaved old tab R n = basisTab tab R n := by
  cases old with
  | none => rfl
  | some pair =>
    rcases pair with ⟨c,rows⟩
    change (if c = n ∧ rows ≠ [] then readFilesRows rows R else basisTab tab R n) = _
    split
    · next h =>
      have he := ho c rows rfl h.1
      have hn : FlatBootReuse.canonical R n ≠ [] := by simpa only [← he] using h.2
      rw [he,canonical_basis I hR n hn,basisRd_eq hR I,basisTab_eq hR I ht]
    · rfl

#print axioms readLinesA_fileLinesARd
#print axioms readFilesRows_basis
#print axioms canonical_basis
#print axioms basisSaved_eq
end Mochi.Foot
