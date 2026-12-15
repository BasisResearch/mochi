import Mochi.Hot.SnapshotPayloadDeferred
import Mochi.Impl.Fast.LoadB

/-! Encode the stored snapshot directly into its byte array. Avoid a complete
List UInt8 encoding whose only consumer converts it back into a byte array. -/
namespace Mochi.Impl.Agent.SnapshotStoredB
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplanAlign SnapshotPayloadDeferred

@[noinline] def putObj (st : FObjs) (o : CObj) : Option (Cli.Hash × FObjs) :=
  FObjs.putB (cobjB.enc o ByteArray.empty) st

theorem putObj_eq (st : FObjs) (o : CObj) : putObj st o = st.putObj cobjC o := by
  rw [putObj,FObjs.putB_eq,BCodec.enc_eq]
  rfl

def finish (st : FState) (on : Option ChangeId) (o : CObj) :
    Except String (FState × Packet) := do
  let cid := st.nextChange
  let some (h, objs) := putObj st.objs o | throw "hash collision"
  let body := (objs.get h).getD ByteArray.empty
  let some s := ({st with objs} : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({s with log := st.log ++ recs},
    ⟨body, writeRecords Codec.bytes recs,
      s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"⟩)

theorem finish_eq (st : FState) (on : Option ChangeId) (o : CObj) :
    finish st on o = SnapshotPayloadDeferred.finish st on o := by
  simp only [finish,SnapshotPayloadDeferred.finish,putObj_eq]
  rfl

 def snapshot (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    (Except String (FState × Packet)) × Memo :=
  match SnapshotMemo.viewDeps st on with
  | .error e => (.error e,m)
  | .ok (v,deps) =>
    let r := SnapshotMemo.snapshotG m st tab on v W st.nextChange deps ⟨ag,it⟩ st.nextId rd
    (finish st on r.1,r.2)

 theorem snapshot_eq (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapshot m st tab W on ag it rd = SnapshotPayloadDeferred.snapshot m st tab W on ag it rd := by
  unfold snapshot SnapshotPayloadDeferred.snapshot
  simp only [finish_eq]
  rfl

 def landResult (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    (Except String Ready) × Memo :=
  if !wfB (mkWorkspaceB files).paths then (.error "the directory is not a valid workspace",m) else
    let r := snapshot m st tab (mkWorkspaceB files) on ag it rd
    (merge r.1 on cid,r.2)

 theorem landResult_eq (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landResult m tab st files ag it rd on cid = SnapshotPayloadDeferred.landResult m tab st files ag it rd on cid := by
  simp only [landResult,SnapshotPayloadDeferred.landResult,snapshot_eq]

#print axioms putObj_eq
#print axioms finish_eq
#print axioms snapshot_eq
#print axioms landResult_eq
end Mochi.Impl.Agent.SnapshotStoredB
