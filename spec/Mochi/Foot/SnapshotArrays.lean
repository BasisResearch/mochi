import Mochi.Foot.PatchFlatLand
import Mochi.Hot.BuiltRootsStream

namespace Mochi.Foot.SnapshotArrays
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def lines (b : BuildF) (v : FView) (f : Tree.Inode) (old : List (Nat × ByteArray))
    (bytes : ByteArray) : BuildF :=
  if BuiltRootsStream.same (old.map Prod.snd) bytes then b
  else b.lineOps v f (old.map BA.entL) (splitLines bytes.toList)

theorem lines_eq (b : BuildF) (v : FView) (f : Tree.Inode) (old : List (Nat × ByteArray))
    (bytes : ByteArray) : lines b v f old bytes = b.lineOpsB v f (old.map BA.entL) bytes := by
  have he : (old.map BA.entL).map Prod.snd = (old.map Prod.snd).map ByteArray.toList := by
    simp only [List.map_map,BA.entL,Function.comp_def]
  simp only [lines,BuildF.lineOpsB,BuiltRootsStream.same_eq,he]

def snapshot (tab : Option TabI) (R : Rd) (P : SidePatch) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) : CObj :=
  let get := UntouchedRd.patchedGet (baseGetRd R on) P
  let tops := (get treePath).treeOps.toList
  snapCore emptyEditView W R.nextChange
    (match on with | none => frontierRd R | some i => [i]) ⟨ag,it⟩ R.nextId rd tops
    (liveOf emptyEditView tops (PatchFlatLand.fileLines tab R P on))
    (fun b f old bytes => lines b emptyEditView f old bytes)

theorem snapshot_eq (tab : Option TabI) (R : Rd) (P : SidePatch) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapshot tab R P W on ag it rd = PatchFlatLand.snapshot tab R P W on ag it rd := by
  simp only [snapshot,PatchFlatLand.snapshot,lines_eq]
  rfl

#print axioms lines_eq
#print axioms snapshot_eq
end Mochi.Foot.SnapshotArrays
