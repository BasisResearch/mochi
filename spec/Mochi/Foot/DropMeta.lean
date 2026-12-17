import Mochi.Foot.LandDropsShared
import Mochi.Foot.ConflictsMeta

/-! Dropped-file history rows observe writes, tree removals, intent and ID.
Read them from compact keys instead of expanding each change's line bodies. -/
namespace Mochi.Foot.DropMeta
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def removed (es : List CEdit) : List Nat := es.filterMap fun e => match e with
  | .tree _ (.rm f) => some f
  | _ => none

theorem removed_eq (es : List CEdit) : removed (atKey es []) = removed es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | tree i r => cases r <;> simp_all [removed,atKey,CEdit.key]
    | line k ks i r => simp_all [removed,atKey,CEdit.key]

def trees (es : List CEdit) : List Tree.Op := es.filterMap fun e => match e with
  | .tree i r => some ⟨i,r,[]⟩
  | _ => none

theorem trees_eq (o : CObj) : trees o.edits = (Thin.expandT o).opsAt treePath := by
  unfold trees Change.opsAt Thin.expandT
  simp only [List.filterMap_map]
  congr 1
  funext e
  cases e with
  | tree i r => simp [Thin.thinEdit,treePath]; rfl
  | line k ks i r => simp [Thin.thinEdit,treePath]; rfl

theorem rmInodes_eq (o : CObj) : rmInodes (Thin.expandT o) = removed o.edits := by
  unfold rmInodes
  rw [← trees_eq o]
  simp only [trees,List.filterMap_filterMap]
  unfold removed
  congr 1
  funext e
  cases e with
  | tree i r => cases r <;> rfl
  | line k ks i r => rfl

def row (main : Std.HashSet Nat) (m : ChangeKeys) : LandDrops.Row :=
  ⟨m.id,main.contains m.id,Std.HashSet.ofList (expandWriteRuns m.writes),
    Std.HashSet.ofList (removed m.tree),
    Std.HashSet.ofList (resolvedIds (⟨m.id,m.deps,[],[],m.info⟩ : Change Mochi.Impl.R))⟩

theorem row_eq (main : Std.HashSet Nat) (o : CObj) :
    row main (changeKeys o) = LandDrops.rowOf main (Thin.expandT o) := by
  simp only [row,changeKeys,expandWriteRuns_eq,removed_eq,LandDrops.rowOf,ReplyRd.thinWrites,rmInodes_eq]
  rfl

def rows (cache : KeyCache) (R : Rd) (main : Std.HashSet Nat) : List LandDrops.Row :=
  R.storeOrder.toList.filterMap fun i => (readKeysCache R.obj cache i).map (row main)

theorem rows_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (main : Std.HashSet Nat) :
    rows cache R main = LandDrops.rowsFor main R := by
  simp only [rows,KeyCache.read_eq cache R hc,LandDrops.rowsFor,ReplyRd.scan]
  congr 1
  funext i
  cases R.obj i <;> simp only [Option.map_none,Option.bind_none,Option.map_some,Option.bind_some,row_eq]

def prepare (cache : KeyCache) (R : Rd) : LandDrops.Data :=
  let es := ConflictsMeta.edgesKeys cache R
  let adj := adjOf es
  let fuel := R.storeOrder.size+1
  let tag := R.main.back?.getD 0
  let main := Std.HashSet.ofList R.main.toList
  ⟨es,adj,fuel,tag,LandDrops.pastThunk adj fuel tag,rows cache R main⟩

theorem prepare_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) : prepare cache R = LandDrops.prepare R := by
  simp only [prepare,LandDrops.prepare,ConflictsMeta.edgesKeys_eq cache R hc,ConflictsMeta.edges_eq,rows_eq cache R hc]

@[noinline] def onTargets (cache : KeyCache) (R : Rd) : List Nat → List (Nat × List ChangeId)
  | [] => []
  | f :: fs =>
    let D := prepare cache R
    (f :: fs).filterMap fun f => match LandDrops.byData D f with
      | [] => none
      | cs => some (f,cs)

theorem onTargets_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (fs : List Nat) :
    onTargets cache R fs = LandDrops.onTargets R fs := by
  cases fs <;> simp only [onTargets,LandDrops.onTargets,prepare_eq cache R hc] <;> rfl

#print axioms removed_eq
#print axioms trees_eq
#print axioms rmInodes_eq
#print axioms row_eq
#print axioms rows_eq
#print axioms prepare_eq
#print axioms onTargets_eq
end Mochi.Foot.DropMeta
