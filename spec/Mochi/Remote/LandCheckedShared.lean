import Mochi.Remote.ReplanPrepared

/-! A successful reply can reuse its certified state for retry recognition.
Callbacks that append bytes retain the original checked path. -/
namespace Mochi.Remote.LandCheckedShared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplanAlign

def appendEmpty (f : String) (as : List Action) : Bool :=
  as.all fun a => match a with
    | .append g b => if g == f then b.isEmpty else true
    | _ => true

theorem appendEmpty_eq (f : String) (as : List Action) :
    appendEmpty f as = (appendedTo f as).isEmpty := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp only [appendEmpty, List.all_cons, appendedTo, List.filterMap_cons,
      Bool.true_and] at * <;> try exact ih
    split <;> simp_all
    rename_i g bs h
    cases bs <;> rfl

def withPost (m : Memo) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) (pr : WorkspaceB × List (List String × String)) :
    (List Action × Option FState) × Memo :=
  let stored := SnapshotPostShared.landResult m tab st pr.1 ag it rd on cid
  match stored.1.2 with
  | none =>
    let r := ReplanDelta.landWith m tab inp json ws o l st dir ag it rd on cid extra pr
    ((r.1, none), r.2)
  | some st2 =>
    let sa := stored.1.1
    if !snapAppends (sa.take 3) then
      ((noOut json sa ++ failA json (errText sa), none), stored.2)
    else
      let r := ReplanReplyFast.reply stored.2 inp json ws dir cid
        (fun st _ c r => extra st c r) pr.2 false (Agent.ResolveThin.report st2 cid)
      ((noOut json sa ++ r.1,
        if appendEmpty objFile r.1 && appendEmpty logFile r.1 then some st2 else none), r.2)

theorem withPost_acts (m : Memo) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) (pr : WorkspaceB × List (List String × String)) :
    ((withPost m tab inp json ws o l st dir ag it rd on cid extra pr).1.1,
      (withPost m tab inp json ws o l st dir ag it rd on cid extra pr).2) =
      ReplanDelta.landWith m tab inp json ws o l st dir ag it rd on cid extra pr := by
  rw [← LandPostShared.landWith_eq]
  unfold withPost LandPostShared.landWith
  dsimp only
  cases hp : (SnapshotPostShared.landResult m tab st pr.1 ag it rd on cid).1.2 with
  | none => rfl
  | some st2 =>
    dsimp only
    split <;> rfl

theorem withPost_state (m : Memo) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) (pr : WorkspaceB × List (List String × String))
    (s : FState) (h : (withPost m tab inp json ws o l st dir ag it rd on cid extra pr).1.2 = some s) :
    st.extend (readLog (appendedTo objFile (withPost m tab inp json ws o l st dir ag it rd on cid extra pr).1.1))
      (readLog (appendedTo logFile (withPost m tab inp json ws o l st dir ag it rd on cid extra pr).1.1)) = .ok s := by
  unfold withPost at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  · next st2 hp =>
    split at h
    · cases h
    · next hsa =>
      simp only [hsa]
      split at h
      · next he =>
        cases h
        have hempty := he
        simp only [Bool.and_eq_true] at hempty
        have ho : appendedTo objFile (ReplanReplyFast.reply
            (SnapshotPostShared.landResult m tab st pr.1 ag it rd on cid).2 inp json ws dir cid
            (fun st _ c r => extra st c r) pr.2 false (Agent.ResolveThin.report s cid)).1 = [] := by
          simpa only [appendEmpty_eq, List.isEmpty_iff] using hempty.1
        have hl : appendedTo logFile (ReplanReplyFast.reply
            (SnapshotPostShared.landResult m tab st pr.1 ag it rd on cid).2 inp json ws dir cid
            (fun st _ c r => extra st c r) pr.2 false (Agent.ResolveThin.report s cid)).1 = [] := by
          simpa only [appendEmpty_eq, List.isEmpty_iff] using hempty.2
        apply ResolvePost.extend_noOut_append json _ ho hl
        apply SnapshotPostShared.landResult_after
        rw [← hp]
      · cases h

def checked (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) : ReplanPrepared.Result (List Action) :=
  let r := withPost m tab inp json ws o l st dir ag it rd on cid extra (p4OnB st files on)
  match r.1.2 with
  | none => ReplanPrepared.landChecked prep m tab inp files json ws o l st dir ag it rd b on cid extra
  | some s =>
    let acts := r.1.1
    if appendEmpty objFile acts && appendEmpty logFile acts then (acts, r.2) else
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB s (preHint st s cid) ag it b files = some cid then (acts, r.2)
       else (failA json "internal error: a retry would not recognise this landing; nothing was changed", r.2))
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then (acts ++ mode, r.2)
        else (failA json "internal error: a retry would not recognise this landing; nothing was changed", r.2)
      | .error e => (failA json s!"internal error: the landing does not load ({e}); nothing was changed", r.2)

theorem checked_eq (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    checked prep m tab inp files json ws o l st dir ag it rd b on cid extra =
      ReplanPrepared.landChecked prep m tab inp files json ws o l st dir ag it rd b on cid extra := by
  have he := withPost_acts m tab inp json ws o l st dir ag it rd on cid extra (p4OnB st files on)
  unfold checked
  dsimp only
  cases hp : (withPost m tab inp json ws o l st dir ag it rd on cid extra (p4OnB st files on)).1.2 with
  | none => rfl
  | some s =>
    have hs := withPost_state m tab inp json ws o l st dir ag it rd on cid extra (p4OnB st files on) s hp
    unfold ReplanPrepared.landChecked
    dsimp only
    rw [← he]
    simp only [appendEmpty_eq, hs]
    rfl

@[csimp] theorem checked_compiler : @ReplanPrepared.landChecked = @checked := by
  funext prep m tab inp files json ws o l st dir ag it rd b on cid extra
  exact (checked_eq prep m tab inp files json ws o l st dir ag it rd b on cid extra).symm

#print axioms appendEmpty_eq
#print axioms withPost_acts
#print axioms withPost_state
#print axioms checked_eq
#print axioms checked_compiler
end Mochi.Remote.LandCheckedShared
