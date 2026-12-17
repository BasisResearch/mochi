import Mochi.Remote.LandCheckedShared
import Mochi.Hot.SnapshotPayloadDeferred
import Mochi.Hot.ReplanReplyClean
import Mochi.Hot.ReportNoReads
import Mochi.Hot.ReplyShapePlan
import Mochi.Remote.BatchShared

/-! The snapshot's stored bytes become an action payload only after reporting
and retry recognition. Append-producing callbacks retain the original path. -/
namespace Mochi.Remote.LandPayloadDeferred
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplanAlign

theorem append_nonempty (p : SnapshotPayloadDeferred.Packet) (tail more : List Action) (json : Bool) :
    LandCheckedShared.appendEmpty objFile (noOut json (p.actions ++ tail) ++ more) = false := by
  cases json <;>
    simp [LandCheckedShared.appendEmpty,noOut,SnapshotPayloadDeferred.Packet.actions,say,SnapshotPayloadDeferred.frame_nonempty]

def checked (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) : ReplanPrepared.Result (List Action) :=
  let pr := p4OnB st files on
  let stored := SnapshotPayloadDeferred.landResult m tab st pr.1 ag it rd on cid
  match stored.1 with
  | .error _ => LandCheckedShared.checked prep m tab inp files json ws o l st dir ag it rd b on cid extra
  | .ok (st2,p,tail) =>
    let r := ReplyShapePlan.reply stored.2 inp json ws dir cid
      extra pr.2 false (Agent.ResolveThin.report st2 cid)
    if LandCheckedShared.appendEmpty objFile r.1 && LandCheckedShared.appendEmpty logFile r.1 then
      let acts := noOut json (p.actions ++ tail) ++ r.1
      let mode := modeStep st acts inp ag it
      if mode.isEmpty then
        (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then (acts,r.2)
         else (failA json "internal error: a retry would not recognise this landing; nothing was changed",r.2))
      else
        match st.extend (readLog (appendedTo objFile (acts ++ mode)))
            (readLog (appendedTo logFile (acts ++ mode))) with
        | .ok st3 =>
          if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then (acts ++ mode,r.2)
          else (failA json "internal error: a retry would not recognise this landing; nothing was changed",r.2)
        | .error e => (failA json s!"internal error: the landing does not load ({e}); nothing was changed",r.2)
    else LandCheckedShared.checked prep m tab inp files json ws o l st dir ag it rd b on cid extra

theorem checked_eq (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    checked prep m tab inp files json ws o l st dir ag it rd b on cid extra =
      LandCheckedShared.checked prep m tab inp files json ws o l st dir ag it rd b on cid extra := by
  unfold checked
  simp only [ReplyShapePlan.reply_eq]
  cases hr : (SnapshotPayloadDeferred.landResult m tab st (p4OnB st files on).1 ag it rd on cid).1 with
  | error e => rfl
  | ok ready =>
    obtain ⟨st2,p,tail⟩ := ready
    dsimp only
    split
    · next he =>
      have hp : SnapshotPostShared.landResult m tab st (p4OnB st files on).1 ag it rd on cid =
          ((p.actions ++ tail,some st2),
            (SnapshotPayloadDeferred.landResult m tab st (p4OnB st files on).1 ag it rd on cid).2) := by
        rw [← SnapshotPayloadDeferred.landResult_eq]
        simp only [hr,SnapshotPayloadDeferred.render]
      simp only [LandCheckedShared.checked,LandCheckedShared.withPost,hp,
        SnapshotPayloadDeferred.first_three,Bool.not_true,Bool.false_eq_true,↓reduceIte,he,
        append_nonempty,Bool.false_and]
      rfl
    · rfl

@[csimp] theorem checked_compiler : @LandCheckedShared.checked = @checked := by
  funext prep m tab inp files json ws o l st dir ag it rd b on cid extra
  exact (checked_eq prep m tab inp files json ws o l st dir ag it rd b on cid extra).symm

#print axioms checked_eq
#print axioms checked_compiler
end Mochi.Remote.LandPayloadDeferred
