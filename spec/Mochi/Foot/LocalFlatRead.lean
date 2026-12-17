import Mochi.Foot.TreeQueryResolve
import Mochi.Foot.RefreshByteViews

/-! Flat-table observations for this reader, without a loaded-state premise. -/
namespace Mochi.Foot.LocalFlatRead
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
set_option maxHeartbeats 2000000

def Exact (R : Rd) (t : TabI) : Prop := ∀ f ids, t.m[f]? = some ids →
  readFlat R (baseGetRd R (some t.c) (fileKey f)).asLines = some ids

theorem build_exact (R : Rd) (i : Nat) : Exact R (buildFlatTab R i) := by
  intro f ids hf
  let tops := (readSnap R i treePath).treeOps.toList
  let fs := match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t
  have h := KeyEnv.buildMap_inv (flatFileRd R i) (fs.map (·.1)) {} (fun _ => .inl (by simp)) f
  change (KeyEnv.buildMap (flatFileRd R i) (fs.map (·.1)))[f]? = some ids at hf
  change (KeyEnv.buildMap (flatFileRd R i) (fs.map (·.1)))[f]? = none ∨
    (KeyEnv.buildMap (flatFileRd R i) (fs.map (·.1)))[f]? = flatFileRd R i f at h
  rcases h with h | h
  · rw [hf] at h; cases h
  · rw [hf] at h
    exact h.symm

theorem lines_readFlat (R : Rd) (r : FRC) : fileLinesARd R r = (do
    let ids ← readFlat R r.asLines
    ids.mapM fun x => (R.text x).map fun b => (x,b)) := by
  rw [readFlat_eq_ops]
  rfl

theorem lines_eq (R : Rd) (t : TabI) (ht : Exact R t) (i f : Nat) :
    fileLinesTab (some t) R (some i) f = fileLinesTab none R (some i) f := by
  unfold fileLinesTab
  dsimp only
  split
  · next hi =>
    have he : t.c = i := by simpa only [flatBaseMatches,beq_iff_eq] using hi
    subst i
    cases hh : t.m[f]? with
    | none => rfl
    | some ids =>
      simp only
      rw [lines_readFlat,ht f ids hh]
      rfl
  · rfl

#print axioms build_exact
#print axioms lines_eq
end Mochi.Foot.LocalFlatRead
