import Mochi.Shell.LocalLandFlat
import Mochi.Foot.TreeReadMapLand

namespace Mochi.Foot.TreeReadMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge.HeadTree

theorem readSnap_map (g : Tree.Op → Tree.Op) (R : Rd) (i : Nat) :
    readSnap (reader g R) i = get g (readSnap R i) := by
  funext p
  by_cases hi : i ∈ R.main
  all_goals cases p <;> simp [readSnap,reader,get,hi,TreePastCut.frc_empty]

theorem flatFile (g : Tree.Op → Tree.Op) (R : Rd) (i f : Nat) :
    flatFileRd (reader g R) i f = flatFileRd R i f := rfl

theorem flatSaved (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (i : Nat) :
    flatSavedAt (reader g R) i = flatSavedAt R i := by
  have K : Keeps (readSnap R i treePath).treeOps.toList g := by
    unfold readSnap
    split
    · exact V.2 i
    · exact ⟨V.1.id,V.1.raw,by intros x hx; cases hx⟩
  have hf : flatFileRd (reader g R) i = flatFileRd R i := funext (flatFile g R i)
  simp only [flatSavedAt,readSnap_map,get_treeOps,flatten_map K,liveFiles_map K.id K.raw,hf]

theorem flatSavedOf_map (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) :
    flatSavedOf (reader g R) = flatSavedOf R := by
  have hm : (reader g R).main = R.main := rfl
  have hf : flatSavedAt (reader g R) = flatSavedAt R := funext (flatSaved g R V)
  simp only [flatSavedOf,hm,hf]

theorem flatRows (g : Tree.Op → Tree.Op) (R : Rd) (c : Nat) (files : List (Tree.Inode × List String)) :
    flatRowsAt (reader g R) c files = flatRowsAt R c files := by
  simp only [flatRowsAt,flatFile]

theorem buildFlat (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (i : Nat) :
    buildFlatTab (reader g R) i = buildFlatTab R i := by
  change (flatSavedAt (reader g R) i).tab = (flatSavedAt R i).tab
  rw [flatSaved g R V]

theorem parentEntries (g : Tree.Op → Tree.Op) (R : Rd) (fr : Option FlatParent) (t : TabI) (n : Nat)
    (xs : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat)) :
    stepParentL (reader g R) fr t n xs m = stepParentL R fr t n xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have he : entryParentRd (reader g R) fr t n x.1 x.2 = entryParentRd R fr t n x.1 x.2 := rfl
    simp only [stepParentL,he,ih]

theorem parentStep (g : Tree.Op → Tree.Op) (R : Rd) (cache : KeyCache) (t : TabI) (n : Nat) :
    stepParentRd cache (reader g R) t n = stepParentRd cache R t n := by
  have hf : flatParent cache (reader g R) = flatParent cache R := rfl
  simp only [stepParentRd,hf,parentEntries]

theorem advanceRaw (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (cache : KeyCache) (tab : Option TabI) :
    advanceFlatParentRaw cache (reader g R) tab = advanceFlatParentRaw cache R tab := by
  have hm : (reader g R).main = R.main := rfl
  simp only [advanceFlatParentRaw,hm,buildFlat g R V,parentStep g R]

end Mochi.Foot.TreeReadMap

namespace Mochi.Shell.FootRead
open Mochi.Foot
theorem landFlatRows_tree (g : Mochi.Tree.Op → Mochi.Tree.Op) (R : Rd)
    (V : TreeReadMap.Valid g R) (busy : Bool) (ob lb : ByteArray) :
    landFlatRows busy ob lb (TreeReadMap.reader g R) = landFlatRows busy ob lb R := by
  have hm : (TreeReadMap.reader g R).main = R.main := rfl
  have hf : flatRowsAt (TreeReadMap.reader g R) = flatRowsAt R := by
    funext c files
    exact TreeReadMap.flatRows g R c files
  unfold landFlatRows
  simp only [hm,TreeReadMap.flatSavedOf_map g R V,hf]

theorem landFlatTabShared_tree (g : Mochi.Tree.Op → Mochi.Tree.Op) (R : Rd)
    (V : TreeReadMap.Valid g R) (busy : Bool) (ob lb : ByteArray) :
    landFlatTabShared busy ob lb (TreeReadMap.reader g R) = landFlatTabShared busy ob lb R := by
  simp only [landFlatTabShared,landFlatRows_tree g R V]

#print axioms landFlatTabShared_tree
end Mochi.Shell.FootRead
