import Mochi.Foot.DerivedOps
import Mochi.Disk.KeyLsm

/-! Group a large import's line edits once. The original objOps filters all
edits again for each key; preserve its key order and per-key positions exactly. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Fast

def lineKeysGrouped (o : CObj) : List Path :=
  FState.dedupT (o.edits.filterMap fun ed => match ed with
    | .line k ks _ _ => some (k :: ks)
    | .tree .. => none) ∅

theorem lineKeysGrouped_eq (o : CObj) : lineKeysGrouped o = keysOf o := by
  unfold lineKeysGrouped keysOf
  rw [FState.dedupT_eq]
  simp only [Std.TreeSet.contains_emptyc, Bool.not_false]
  rw [List.filter_eq_self.2 (by simp)]
  rfl

@[noinline] def objOpsGrouped (o : CObj) : List COp :=
  let groups := FState.groupLines o.edits
  (lineKeysGrouped o).flatMap fun p => ((groups.getD p []).zipIdx).map fun (ir,j) =>
    ⟨ir.1,ir.2,o.id,j⟩

theorem objOpsGrouped_eq (o : CObj) : objOpsGrouped o = objOps o := by
  simp only [objOpsGrouped, objOps, lineKeysGrouped_eq, FState.groupLines_getD]
  rfl

@[csimp] theorem objOps_eq_grouped : @objOps = @objOpsGrouped := by
  funext o
  exact (objOpsGrouped_eq o).symm

/-- The writer table needs all keys, including the tree key, in the same order. -/
def writerStepGrouped (get : Nat → Option CObj) (i : Nat)
    (m : Std.HashMap Path (List Nat)) : Std.HashMap Path (List Nat) :=
  match get i with
  | none => m
  | some o => (FState.dedupT (o.edits.map (·.key)) ∅).foldl
      (fun m p => m.insert p (i :: m.getD p [])) m

theorem writerStepGrouped_eq (get : Nat → Option CObj) (i : Nat)
    (m : Std.HashMap Path (List Nat)) : writerStepGrouped get i m = Mochi.Disk.stepG get i m := by
  cases ho : get i with
  | none => simp only [writerStepGrouped, Mochi.Disk.stepG, ho]
  | some o =>
    have hd : FState.dedupT (o.edits.map CEdit.key) ∅ = (o.edits.map CEdit.key).eraseDups := by
      rw [FState.dedupT_eq]
      simp only [Std.TreeSet.contains_emptyc, Bool.not_false]
      rw [List.filter_eq_self.2 (by simp)]
    have hw : (Mochi.Forge.Thin.expandT o).writes = o.edits.map CEdit.key := by
      simp only [Mochi.Forge.Thin.expandT, Mochi.Change.writes, List.map_map]
      congr 1
      funext e
      cases e <;> rfl
    simp only [writerStepGrouped, Mochi.Disk.stepG, ho, hw, hd]

/-- Build the bucket array once, rather than once for each bucket lookup. -/
@[noinline] def writersTabsShared (W : Std.HashMap Path (List ChangeId)) (B : Nat) :
    List Nat × List UInt8 × List (ChangeId × Nat × Nat) × List Nat :=
  let A := Mochi.Disk.grpArr B W.keys
  let K := ((List.range B).map fun b => A[b]?.getD []).flatten
  (Mochi.Disk.keyCellsF B W.keys, Mochi.Disk.blobK K,
    Mochi.Disk.spanRows 0 (Mochi.Disk.wList W K), Mochi.Disk.flatDeps (Mochi.Disk.wList W K))

theorem writersTabsShared_eq (W : Std.HashMap Path (List ChangeId)) (B : Nat) :
    writersTabsShared W B = Mochi.Disk.writersTabs W B := by
  change Mochi.Disk.writersTabsF W B = Mochi.Disk.writersTabs W B
  exact Mochi.Disk.writersTabsF_eq W B

#print axioms lineKeysGrouped_eq
#print axioms objOpsGrouped_eq
#print axioms objOps_eq_grouped
#print axioms writerStepGrouped_eq
#print axioms writersTabsShared_eq
end Mochi.Foot
