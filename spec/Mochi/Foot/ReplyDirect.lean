import Mochi.Foot.PreviewRead

namespace Mochi.Foot.PreviewRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem self_foot {s : FState} (I : s.Inv) (N : Need) : FootOK2 s s N where
  main := rfl
  mainSet _ := rfl
  storeOrder := rfl
  nextId := rfl
  nextChange := rfl
  headIs := rfl
  log := rfl
  objs _ := rfl
  changes _ _ := rfl
  treeOps _ _ := rfl
  treeIds _ _ := rfl
  lineOps _ _ := rfl
  changesSub _ _ h := h
  snaps _ _ _ _ := rfl
  head _ _ := rfl
  env := ⟨fun _ _ => rfl, fun i o hi ho => (I.envWF i o ho) ▸ hi, fun _ _ _ _ _ _ _ _ => rfl⟩
  anc _ _ := rfl
  texts _ _ _ _ _ _ := rfl
  textsSub _ _ h := h
  ancC _ _ := rfl

/-- P5's concrete read reply with a callback already computed in the read
context. Its state argument is erased by extraOf; no footprint is built. -/
def replyDirect (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ReadExtra) (dropped : List (List String × String)) (retry : Bool)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  replyF R inp json ws dir cid (extraOf extra) dropped retry (.ok (default, c, r))

/-- No additional footprint or callback-observation assumption is needed:
all store observations are the existing reads and the supplied read callback. -/
theorem replyDirect_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv)
    (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ReadExtra) (dropped : List (List String × String)) (retry : Bool)
    (c : Change Mochi.Impl.R) (r : Report) :
    replyDirect R inp json ws dir cid extra dropped retry c r =
      landReplyOfO inp json ws dir cid (extraOf extra) dropped retry (.ok (s,c,r)) := by
  exact reply_sound R s s inp json ws dir cid (extraOf extra) dropped retry c r I hR
    (self_foot I _) (extraOf_local extra _ _ c r)

theorem replyDirect_files (R : Rd) (inp : Input) (files : List (List String × Bytes))
    (json : Bool) (ws dir : String) (cid : ChangeId) (extra : ReadExtra)
    (dropped : List (List String × String)) (retry : Bool)
    (c : Change Mochi.Impl.R) (r : Report) :
    replyDirect R {inp with files} json ws dir cid extra dropped retry c r =
      replyDirect R inp json ws dir cid extra dropped retry c r := rfl

/-- This erasure is exactly the previous virtual-footprint/P5 reply path. -/
theorem replyDirect_fresh (needR : Rd → ChangeId → Need) (F : FState) (R : Rd) (o : CObj)
    (inp : Input) (json : Bool) (ws dir : String) (extra : ReadExtra)
    (dropped : List (List String × String)) (retry : Bool) :
    (match ReportRd.report (result R o) o.id with
     | .error e => failA json e
     | .ok (c,r) => replyDirect (result R o) inp json ws dir o.id extra dropped retry c r) =
      replyFresh needR replyF F R o inp json ws dir extra dropped retry := by
  unfold replyFresh
  dsimp only
  cases ReportRd.report (result R o) o.id <;> rfl

theorem reply_congr (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra extra' : Agent.Extra) (dropped : List (List String × String)) (retry : Bool)
    (s : FState) (c : Change Mochi.Impl.R) (r : Report)
    (hx : extra s (Mochi.Forge.Thin.storeOfT s) c r = extra' s (Mochi.Forge.Thin.storeOfT s) c r) :
    landReplyOfO inp json ws dir cid extra dropped retry (.ok (s,c,r)) =
      landReplyOfO inp json ws dir cid extra' dropped retry (.ok (s,c,r)) := by
  rw [landReplyOfO_eq_V]
  unfold landReplyOfOV
  dsimp only
  rw [hx]

end Mochi.Foot.PreviewRd
