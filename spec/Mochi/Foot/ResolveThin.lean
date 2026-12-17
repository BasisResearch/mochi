import Mochi.Foot.ResolveReply
import Mochi.Hot.ResolveThin

/-! A resolve callback's explicit compact-change contract. The concrete
resolve callback satisfies it; arbitrary callbacks keep the original path. -/
namespace Mochi.Foot.ResolveThin
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge Mochi.Forge.Json

def ExtraThin (extra : ResolveReply.Extra0) : Prop :=
  ∀ st c r, extra st (Forge.Thin.thin c) r = extra st c r

theorem own_thin (c : Change R) : ownInode (Forge.Thin.thin c) = ownInode c := by
  funext f
  unfold ownInode
  rw [Forge.Thin.writes_thin, removesB_thin]

theorem declReads_thin (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    ReplyRd.declReadsV v (Forge.Thin.thin c) span = ReplyRd.declReadsV v c span := by
  unfold ReplyRd.declReadsV
  rw [touched_thin]

theorem span_thin (R2 : Rd) (v : ReplyRd.View) (c : Change R) (P : ChangeId → Bool) :
    ReplyRd.spanTabW R2 v (Forge.Thin.thin c) P = ReplyRd.spanTabW R2 v c P := rfl

theorem witnesses_thin (R2 : Rd) (inM : ChangeId → Bool) (c : Change R) (P : ChangeId → Bool)
    (rs : List (Nat × String)) :
    ReplyRd.witnesses R2 inM (Forge.Thin.thin c) P rs = ReplyRd.witnesses R2 inM c P rs := rfl

theorem hunks_thin_c (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    Agent.reportHunks st src (Forge.Thin.thin c) r = Agent.reportHunks st src c r := rfl

theorem reportJ_thin_c (src : Repo.Src) (R2 : Rd) (c : Change R) (r : Report) :
    ReplyRd.reportJ src R2 (Forge.Thin.thin c) r = ReplyRd.reportJ src R2 c r := rfl

theorem events_thin_c (now : Nat) (ws : String) (src : Repo.Src) (R2 : Rd) (c : Change R) (r : Report) :
    ReplyRd.landEvents now ws src R2 (Forge.Thin.thin c) r = ReplyRd.landEvents now ws src R2 c r := rfl

/-- The reply does not observe operation pasts when its callback does not. -/
theorem reply_thin (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ResolveReply.Extra0) (h : ExtraThin extra)
    (dropped : List (List String × String)) (retry : Bool) (st : FState) (c : Change R) (r : Report) :
    ResolveReply.reply inp json ws dir cid extra dropped retry (.ok (st, Forge.Thin.thin c, r)) =
      ResolveReply.reply inp json ws dir cid extra dropped retry (.ok (st, c, r)) := by
  have he := h st c r
  unfold ResolveReply.reply
  simp only [declReads_thin, span_thin, witnesses_thin, ResolveReply.droppedOwnMemo_eq,
    own_thin, removesB_thin, Forge.Thin.writes_thin, reportJ_thin_c, events_thin_c,
    hunks_thin_c, he]
  rfl

theorem indexed_thin (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ResolveReply.Extra0) (h : ExtraThin extra)
    (dropped : List (List String × String)) (retry : Bool) (st : FState) (c : Change R) (r : Report) :
    ResolveReply.indexedReply inp json ws dir cid extra dropped retry (.ok (st, Forge.Thin.thin c, r)) =
      ResolveReply.indexedReply inp json ws dir cid extra dropped retry (.ok (st, c, r)) := by
  rw [ResolveReply.indexedReply_eq, ResolveReply.indexedReply_eq]
  exact reply_thin inp json ws dir cid extra h dropped retry st c r

theorem indexed_report_eq (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ResolveReply.Extra0) (h : ExtraThin extra)
    (dropped : List (List String × String)) (retry : Bool) (st : FState) :
    ResolveReply.indexedReply inp json ws dir cid extra dropped retry (Agent.ResolveThin.report st cid) =
      ResolveReply.indexedReply inp json ws dir cid extra dropped retry
        (ResolveReach.report st (HotIx.build st) cid) := by
  rw [Agent.ResolveThin.report_eq]
  cases hr : ResolveReach.report st (HotIx.build st) cid with
  | error e => rfl
  | ok v =>
    obtain ⟨s, c, r⟩ := v
    exact indexed_thin inp json ws dir cid extra h dropped retry s c r

def withLandState (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : ResolveReply.Extra0)
    (pr : WorkspaceB × List (List String × String)) : List Action × Option FState :=
  let (sa, post) := ResolvePost.landResult st pr.1 ag it rd on cid
  match post with
  | none => (landWithOnHKB inp json ws o l st dir ag it rd on cid (fun st _ c r => extra st c r) pr, none)
  | some st2 =>
    if !snapAppends (sa.take 3) then (noOut json sa ++ failA json (errText sa), none) else
    let ta := ResolveReply.indexedReply inp json ws dir cid extra pr.2 false (Agent.ResolveThin.report st2 cid)
    (noOut json sa ++ ta,
      if (appendedTo objFile ta).isEmpty && (appendedTo logFile ta).isEmpty then some st2 else none)

theorem withLandState_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : ResolveReply.Extra0) (h : ExtraThin extra)
    (pr : WorkspaceB × List (List String × String)) :
    withLandState inp json ws o l st dir ag it rd on cid extra pr =
      ResolveReply.withLandState inp json ws o l st dir ag it rd on cid extra pr := by
  unfold withLandState ResolveReply.withLandState
  cases ResolvePost.landResult st pr.1 ag it rd on cid with
  | mk sa post =>
    cases post with
    | none => rfl
    | some s =>
      dsimp only
      split
      · rfl
      · simp only [indexed_report_eq inp json ws dir cid extra h]

def checked (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : ResolveReply.Extra0) : List Action :=
  let pr := p4OnB st files on
  let (acts, post) := withLandState inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  let result : Except String FState := match post with
    | some st2 => .ok st2
    | none => st.extend (readLog x) (readLog y)
  match result with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem checked_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : ResolveReply.Extra0) (h : ExtraThin extra) :
    checked inp files json ws o l st dir ag it rd b on cid extra =
      ResolveReply.checkedState inp files json ws o l st dir ag it rd b on cid extra := by
  unfold checked ResolveReply.checkedState
  simp only [withLandState_eq inp json ws o l st dir ag it rd on cid extra h]
  rfl

#print axioms reply_thin
#print axioms checked_eq
end Mochi.Foot.ResolveThin
