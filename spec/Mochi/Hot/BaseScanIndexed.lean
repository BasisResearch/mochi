import Mochi.Hot.BaseScan
import Mochi.Impl.Agent.TreeReportsFast

/-! The fused base analysis shares indexed root and location queries. -/
namespace Mochi.Impl.Agent.BaseScanIndexed
open Mochi Mochi.Impl Mochi.Impl.TreeK Mochi.Tree

def tree (ops : List Tree.Op) : List (Inode × Loc) × List Inode :=
  let G := groups ops
  let fs := dedupN ∅ (ops.map Op.inode)
  let t := lenientPlacesG ops
  let R := growS t (t.length + 1) ∅
  let locs := locationGroups t
  ((t.filter fun e => R.contains e.1).map fun e =>
    if (locs.getD e.2 []).any (fun e' => e'.1 < e.1)
    then (e.1, (e.2.1, clashName e.2.2 e.1)) else e,
   (fs.filter fun f => placeOfF G f == none) ++
    (t.filter fun e => !R.contains e.1 ||
      (locs.getD e.2 []).any (fun e' => e'.1 != e.1)).map (·.1))

theorem tree_eq (ops : List Tree.Op) : tree ops = BaseScan.tree ops := by
  apply Prod.ext
  · change lenientTreeG ops = lenientTree ops
    exact lenientTreeG_eq ops
  · change treeConflictsG ops = treeConflicts ops
    exact treeConflictsG_eq ops

@[csimp] theorem tree_eq_indexed : @BaseScan.tree = @tree := by
  funext ops
  exact (tree_eq ops).symm

#print axioms tree_eq
#print axioms tree_eq_indexed
end Mochi.Impl.Agent.BaseScanIndexed
