import Mochi.Hot.ThunkedK
import Mochi.Hot.LandB

/-! Refresh still enters the list-workspace snapshot path. Reuse the proved
byte-array snapshot implementation, retaining all original store actions and
the original recovery fallback. No state-validity premise is required. -/

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- The existing list workspace, represented as byte arrays at the snapshot
boundary. This does not render any base-view file as a byte list. -/
def refreshWorkspaceA (files : List (List String × Bytes)) : WorkspaceB :=
  files.map fun (p, b) => (p, b.toByteArray)

theorem refreshWorkspaceA_toW (files : List (List String × Bytes)) :
    (refreshWorkspaceA files).toW = files := by
  simp only [refreshWorkspaceA, WorkspaceB.toW, List.map_map,
    Function.comp_def, BA.toList_toByteArray]
  induction files with
  | nil => rfl
  | cons x xs ih => cases x; simp only [List.map_cons, ih]

def refreshSnapA (st : FState) (files : List (List String × Bytes))
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) : List Action :=
  snapOnB st (refreshWorkspaceA files) on ag it rd

theorem refreshSnapA_eq (st : FState) (files : List (List String × Bytes))
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    refreshSnapA st files on ag it rd = snapOn st files on ag it rd := by
  simp only [refreshSnapA, snapOnB_eq, refreshWorkspaceA_toW]

def landStoreOnKA (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes))
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId) : List Action :=
  let a1 := refreshSnapA st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

theorem landStoreOnKA_eq (o l : Thunk Bytes) (st : FState)
    (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKA o l st files dir ag it rd on cid =
      landStoreOnK o l st files dir ag it rd on cid := by
  simp only [landStoreOnKA, landStoreOnK, refreshSnapA_eq]
  rfl

@[csimp] theorem landStoreOnK_eq_array : @landStoreOnK = @landStoreOnKA := by
  funext o l st files dir ag it rd on cid
  exact (landStoreOnKA_eq o l st files dir ag it rd on cid).symm

end Mochi.Impl.Agent
