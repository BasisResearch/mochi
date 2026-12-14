import Mochi.Remote.ReplanDelta
import Mochi.Hot.SnapshotPostShared

namespace Mochi.Remote.LandPostShared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplanAlign

def landWith (m : Memo) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) (pr : WorkspaceB × List (List String × String)) :
    ReplanDelta.Result (List Action) :=
  let stored := SnapshotPostShared.landResult m tab st pr.1 ag it rd on cid
  match stored.1.2 with
  | none => ReplanDelta.landWith m tab inp json ws o l st dir ag it rd on cid extra pr
  | some st2 =>
    let sa := stored.1.1
    if !snapAppends (sa.take 3) then (noOut json sa ++ failA json (errText sa), stored.2) else
    let res := ReplanReplyFast.reply stored.2 inp json ws dir cid
      (fun st _ c r => extra st c r) pr.2 false (Agent.ResolveThin.report st2 cid)
    (noOut json sa ++ res.1, res.2)

theorem landWith_eq (m : Memo) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) (pr : WorkspaceB × List (List String × String)) :
    landWith m tab inp json ws o l st dir ag it rd on cid extra pr =
      ReplanDelta.landWith m tab inp json ws o l st dir ag it rd on cid extra pr := by
  have he := SnapshotPostShared.landResult_acts m tab o l st pr.1 dir ag it rd on cid
  unfold landWith
  dsimp only
  cases hp : (SnapshotPostShared.landResult m tab st pr.1 ag it rd on cid).1.2 with
  | none => rfl
  | some st2 =>
    have ha := SnapshotPostShared.landResult_after (m := m) (tab := tab) (st := st)
      (files := pr.1) (ag := ag) (it := it) (rd := rd) (on := on) (cid := cid)
      (as := (SnapshotPostShared.landResult m tab st pr.1 ag it rd on cid).1.1)
      (by rw [← hp])
    unfold ReplanDelta.landWith
    rw [← he]
    simp only [ha]

@[csimp] theorem landWith_compiler : @ReplanDelta.landWith = @landWith := by
  funext m tab inp json ws o l st dir ag it rd on cid extra pr
  exact (landWith_eq m tab inp json ws o l st dir ag it rd on cid extra pr).symm

#print axioms landWith_eq
#print axioms landWith_compiler
end Mochi.Remote.LandPostShared
