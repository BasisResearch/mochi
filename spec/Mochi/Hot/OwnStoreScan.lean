import Mochi.Foot.LandDropsShared
import Mochi.Hot.ReplyShapeBorrowed

/-! Loaded ownership scans need only paths, tree edits and metadata. Borrow
inherited edits and never build a per-change line-id index for these reads. -/
namespace Mochi.Impl.Agent.OwnStoreScan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot Mochi.Forge

@[noinline] def edges (st : FState) : List (Nat × Nat) :=
  st.storeOrder.toList.flatMap fun i => match st.changes[i]? with
    | none => []
    | some o => o.deps.map (o.id,·)

theorem edges_eq (st : FState) : edges st = ReplyRd.edges (Rd.ofState st) := by
  unfold edges ReplyRd.edges ReplyRd.flatScan
  rfl

theorem row_shape (ms : Std.HashSet Nat) (c : Change R) :
    LandDrops.rowOf ms (ReplyShape.shape c) = LandDrops.rowOf ms c := by
  simp only [LandDrops.rowOf,ReplyShape.id,ReplyShape.writes,rmInodes,ReplyShape.tree]
  rfl

@[noinline] def rows (ms : Std.HashSet Nat) (st : FState) : List LandDrops.Row :=
  st.storeOrder.toList.filterMap fun i => (st.changes[i]?).map fun o =>
    LandDrops.rowOf ms (ReplyShapeBorrowed.compact o)

theorem rows_eq (ms : Std.HashSet Nat) (st : FState) :
    rows ms st = LandDrops.rowsFor ms (Rd.ofState st) := by
  unfold rows LandDrops.rowsFor ReplyRd.scan
  simp only [Rd.ofState]
  congr 1
  funext i
  cases ho : st.changes[i]? with
  | none => rfl
  | some o =>
    simp only [Rd.ofState,ho,Option.map_some,Option.bind_some,
      ReplyShapeBorrowed.compact_eq,ReplyShape.compact_eq,row_shape]

@[noinline] def written (st : FState) (q : Nat → Bool) : List Nat :=
  let ms := Std.HashSet.ofList st.main.toList
  dedupH (st.storeOrder.toList.flatMap fun i => match st.changes[i]? with
    | none => []
    | some o => if ms.contains o.id then
        (((ReplyShapeBorrowed.compact o).writes).filterMap keyInode).filter q else [])

theorem written_eq (st : FState) (q : Nat → Bool) : written st q = ReplyRd.written (Rd.ofState st) q := by
  unfold written ReplyRd.written ReplyRd.flatScan
  dsimp only [Rd.ofState]
  apply congrArg (fun xs : List Nat => dedupH xs)
  apply Mochi.Impl.Fast.flatMap_congr'
  intro i hi
  cases ho : st.changes[i]? with
  | none => rfl
  | some o =>
    simp only [Rd.ofState,ho,ReplyShapeBorrowed.compact_eq,ReplyShape.compact_eq,ReplyShape.writes]
    rfl

@[noinline] def prepare (st : FState) : LandDrops.Data :=
  let es := edges st
  let adj := adjOf es
  let fuel := st.storeOrder.size+1
  let tag := st.main.back?.getD 0
  let main := Std.HashSet.ofList st.main.toList
  ⟨es,adj,fuel,tag,LandDrops.pastThunk adj fuel tag,rows main st⟩

theorem prepare_eq (st : FState) : prepare st = LandDrops.prepare (Rd.ofState st) := by
  simp only [prepare,edges_eq,rows_eq,LandDrops.prepare,Rd.ofState]

@[noinline] def onTargets (st : FState) : List Nat → List (Nat × List ChangeId)
  | [] => []
  | fs@(_ :: _) =>
    let D := prepare st
    fs.filterMap fun f => match LandDrops.byData D f with
      | [] => none
      | cs => some (f,cs)

theorem onTargets_eq (st : FState) (fs : List Nat) :
    onTargets st fs = LandDrops.onTargets (Rd.ofState st) fs := by
  cases fs <;> simp only [onTargets,LandDrops.onTargets,prepare_eq] <;> rfl

def own (st : FState) (c : Change R) : List (Nat × List ChangeId) :=
  let w := Std.HashSet.ofList c.writes
  let rm := Std.HashSet.ofList (rmInodes c)
  onTargets st (LandDrops.targets (Rd.ofState st) (written st fun f => w.contains (fileKey f) || rm.contains f))

theorem own_eq (st : FState) (c : Change R) :
    own st c = LandDrops.own ⟨{}⟩ (Rd.ofState st) c := by
  have hv : (⟨{}⟩ : KeyCache).Valid (Rd.ofState st) := by intro i m h; simp at h
  simp only [own,onTargets_eq,written_eq,LandDrops.own,LandDrops.on,
    ReplyRd.writtenKeys_eq _ _ hv]

#print axioms edges_eq
#print axioms row_shape
#print axioms rows_eq
#print axioms written_eq
#print axioms prepare_eq
#print axioms onTargets_eq
#print axioms own_eq
end Mochi.Impl.Agent.OwnStoreScan
