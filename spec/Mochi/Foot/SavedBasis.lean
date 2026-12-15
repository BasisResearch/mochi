import Mochi.Foot.FlatBootReuse
import Mochi.Foot.StatusBasisRd
import Mochi.Foot.KeyRead

/-! The complete canonical saved rows already contain the directory paths and
negative line results. A status basis need not refold the historical tree. -/
namespace Mochi.Foot.SavedBasis
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Foot Mochi.Foot.FlatBootReuse

 theorem fileLines_readLines (R : Rd) (r : FRC) : fileLinesARd R r = readLinesA R r := by
  rw [fileLinesARd_eq_functional]
  unfold fileLinesFunctional readLinesA
  rw [readFlat_eq_functional]
  rfl

 theorem readFiles_basis (R : Rd) (n : Nat) : readFilesB R n = basisRd R n := by
  unfold readFilesB basisRd viewFilesRd
  simp only [fileLines_readLines]
  rfl

 theorem canonical_rows (R : Rd) (n : Nat) (hne : canonical R n ≠ []) :
    RowsFor R n (canonical R n) := by
  refine ⟨?_,flatRowsAt_ids R n (flatSavedAt R n).files⟩
  cases hf : TreeK.flatten ⟨(readSnap R n treePath).treeOps.toList⟩ with
  | none =>
    have he : canonical R n = [] := by simp only [canonical,flatSavedAt,hf,flatRowsAt,List.map_nil]
    exact (hne he).elim
  | some t =>
    refine ⟨t,rfl,?_⟩
    rw [canonical,flatRowsAt_files]
    simp only [flatSavedAt,hf]

 theorem canonical_basis {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (n : Nat) (hne : canonical R n ≠ []) :
    readFilesRows (canonical R n) R = basisRd R n := by
  obtain ⟨⟨t,hflat,hfiles⟩,hids⟩ := canonical_rows R n hne
  rw [readFilesRows_eq I hR n (canonical R n) t hflat hfiles hids,
    readFilesKeyB_eq I hR,readFiles_basis]

/-- An empty canonical row set may mean an invalid tree, so keep the original
basis for it. Matching nonempty rows certify both paths and missing results. -/
def basis (saved : Option SavedRows) (tab : Option TabI) (R : Rd) (n : Nat) : Option WorkspaceB :=
  match saved with
  | some (c,rows) => if c = n ∧ rows ≠ [] then readFilesRows rows R else basisTab tab R n
  | none => basisTab tab R n

 theorem basis_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (saved : Option SavedRows) (tab : Option TabI) (ht : TabIFor st tab)
    (hr : ∀ c rows, saved = some (c,rows) → rows = canonical R c) (n : Nat) :
    basis saved tab R n = basisTab tab R n := by
  unfold basis
  cases hs : saved with
  | none => rfl
  | some r =>
    obtain ⟨c,rows⟩ := r
    change (if c = n ∧ rows ≠ [] then readFilesRows rows R else basisTab tab R n) = _
    by_cases hg : c = n ∧ rows ≠ []
    · rw [if_pos hg]
      obtain ⟨hcn,hne⟩ := hg
      subst c
      have he := hr n rows hs
      rw [he]
      exact (canonical_basis I hR n (he ▸ hne)).trans
        ((basisRd_eq hR I n).trans (basisTab_eq hR I ht n).symm)
    · rw [if_neg hg]

#print axioms fileLines_readLines
#print axioms readFiles_basis
#print axioms canonical_rows
#print axioms canonical_basis
#print axioms basis_eq
end Mochi.Foot.SavedBasis
