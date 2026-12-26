import Mochi.Foot.ReplyDirect
import Mochi.Foot.SnapshotPlan
import Mochi.Foot.RetryRead

namespace Mochi.Foot.PreviewRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

abbrev ReadCallback := Rd → ReadExtra

def landWith (R : Rd) (inp : Input) (json : Bool) (ws dir : String)
    (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (dropped : List (List String × String)) (extra : ReadCallback) : List Action :=
  let o := snapshotObjRd R (mkWorkspaceB W) on ag it rd
  let A := result R o
  noOut json (landActions o on) ++
    (match ReportRd.report A o.id with
     | .error e => failA json e
     | .ok (c,r) => replyDirect A inp json ws dir o.id (extra A) dropped false c r)

set_option maxHeartbeats 1000000 in
theorem landWith_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hload : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (inp : Input) (json : Bool) (ws dir : String) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (dropped : List (List String × String))
    (extra : ReadCallback) (oldExtra : Agent.Extra)
    (hw : wfB (mkWorkspaceB W).paths = true)
    (hm : ∀ i, on = some i → R.main.contains i = true)
    (hh : R.hasObj (objHash (cobjC.enc (snapshotObjRd R (mkWorkspaceB W) on ag it rd))) = false)
    (hx : let o := snapshotObjRd R (mkWorkspaceB W) on ag it rd
      ∀ (u : FState) (c : Change Mochi.Impl.R) (r : Report),
        (result R o).Agrees u → u.Inv → CacheShape u → hotRep u o.id = .ok (u,c,r) →
        extra (result R o) c r = oldExtra u (Thin.storeOfT u) c r)
    (o l : Thunk Bytes) :
    let obj := snapshotObjRd R (mkWorkspaceB W) on ag it rd
    ∃ u, st.extend [cobjC.enc obj]
          ([Record.submit (objHash (cobjC.enc obj)), Record.land obj.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      (result R obj).Agrees u ∧ u.Inv ∧ CacheShape u ∧
      landWithOnHKB inp json ws o l st dir ag it rd on st.nextChange oldExtra (W,dropped) =
        landWith R inp json ws dir W on ag it rd dropped extra := by
  dsimp only
  let obj := snapshotObjRd R (mkWorkspaceB W) on ag it rd
  obtain ⟨u, he, hA, Iu, Cu, ob2, lb2, hlu⟩ := snapshot_result_ok hload I hR (mkWorkspaceB W) on ag it rd hm hh
  refine ⟨u, he, hA, Iu, Cu, ?_⟩
  have hm' : ∀ i, on = some i → st.mainSet.contains i = true := by
    intro i hi
    apply (I.mainSet i).2
    have hmi : st.main.contains i = true := by rw [← hR.main]; exact hm i hi
    simpa using hmi
  have hsa := landStore_actions I hR W on ag it rd hw hm' hh o l dir
  have hid : obj.id = st.nextChange := by
    dsimp only [obj]
    rw [snapshotObjRd_eq hR I]
    cases on <;> rfl
  unfold landWithOnHKB landWith
  dsimp only
  rw [hsa]
  have happ : snapAppends ((landActions obj on).take 3) = true := by cases on <;> rfl
  dsimp only [obj] at happ
  simp only [happ, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [after_landActions, he]
  rw [← hid]
  have hrep := ReportRd.report_eq hA Iu Cu obj.id
  dsimp only [obj] at hrep
  rw [hrep]
  change noOut json (landActions obj on) ++ landReplyOfO inp json ws dir obj.id oldExtra dropped false (hotRep u obj.id) =
    noOut json (landActions obj on) ++ (match (hotRep u obj.id).map (fun (_,c,r) => (c,r)) with
      | .error e => failA json e
      | .ok (c,r) => replyDirect (result R obj) inp json ws dir obj.id (extra (result R obj)) dropped false c r)
  cases hp : hotRep u obj.id with
  | error e => rfl
  | ok x =>
    obtain ⟨u', c, r⟩ := x
    have hu' := hotRep_state hp
    subst u'
    have hf := replyDirect_eq hA Iu inp json ws dir obj.id (extra (result R obj)) dropped false c r
    have hc := reply_congr inp json ws dir obj.id oldExtra (extraOf (extra (result R obj))) dropped false u c r
      (hx u c r hA Iu Cu hp).symm
    dsimp only [Except.map]
    exact congrArg (fun xs => noOut json (landActions obj on) ++ xs) (hc.trans hf.symm)



/-- The mode ops a landing would add, read from the reader of the store the
landing leaves (C27-R-modes-land). The preview predicts a landing only when
there are none; with a mode op to make, it refuses and the landing is planned on
the loaded state, which lands the mode change with it. -/
def modeOpsRd (A : Rd) (inp : Input) : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind) :=
  match inp.modes with
  | none => []
  | some ms =>
    let tops := (A.head treePath).treeOps.toList
    let t := lenientTree tops
    modeOpsFor tops t ((liveFiles tops t).filter fun x => !x.2.contains ".mochi") ms

/-- The state after a batch whose appended bytes are known frames. -/
theorem afterOn_eq_of_frames {st u : FState} {acts : List Action} {xs ys : List Bytes}
    {r : Except String FState} (hx : appendedTo objFile acts = frames xs)
    (hy : appendedTo logFile acts = frames ys) (he : st.extend xs ys = .ok u)
    (h : afterOnW st acts = some r) : r = .ok u := by
  unfold afterOnW at h
  split at h
  · rw [hx, hy, unframe_frames, unframe_frames] at h
    rw [← Option.some.inj h, he]
  · cases h

/-- **No mode op in the reader is no mode change in the landing**: the reader
answers the head key the mode step reads (`Rd.Agrees.head`). -/
theorem modeActs_of_rd {A : Rd} {u : FState} (hA : A.Agrees u) (inp : Input) (ag it : String)
    (h : (modeOpsRd A inp).isEmpty = true) : modeActs u inp ag it = [] := by
  unfold modeOpsRd at h
  unfold modeActs
  dsimp only
  split
  · rfl
  · next ms hms =>
    rw [hms] at h
    dsimp only at h
    rw [hA.head treePath] at h
    unfold modeChange
    rw [if_pos (by exact h)]

/-- Filter the same raw proposals as the loaded mode step. -/
def modeEditsRd (A : Rd) (inp : Input) : List ModeOp :=
  editedModes A.main (fun i => (A.snap i treePath).treeOps.toList) inp.base (modeOpsRd A inp)
    (modePrior (A.head treePath).treeOps.toList inp.modes (modeOpsRd A inp))

theorem modeEditsRd_eq {A : Rd} {u : FState} (hA : A.Agrees u) (inp : Input) :
    modeEditsRd A inp = landingModes u inp := by
  unfold modeEditsRd landingModes modeOpsForInput modeOpsRd
  cases h : inp.modes with
  | none => rfl
  | some ms =>
    simp only [hA.head, hA.main]
    rw [show u.head.get treePath = u.headView.get treePath from rfl]
    unfold editedModes
    split
    · rfl
    · cases Base.parse inp.base with
      | none => rfl
      | some b =>
        cases b with
        | head fr => rfl
        | change n =>
          cases u.main.back? with
          | none => rfl
          | some c =>
            dsimp only
            split
            · next hm =>
              simp only [Bool.and_eq_true] at hm
              obtain ⟨hn,hc⟩ := hm
              rw [hA.snap n (by simpa using hn),hA.snap c (by simpa using hc)]
            · rfl
theorem modeStep_of_edits {A : Rd} {st u : FState} {acts : List Action} {xs ys : List Bytes}
    (hx : appendedTo objFile acts = frames xs) (hy : appendedTo logFile acts = frames ys)
    (he : st.extend xs ys = .ok u) (hA : A.Agrees u) (inp : Input) (ag it : String)
    (h : (modeEditsRd A inp).isEmpty = true) : modeStep st acts inp ag it = [] := by
  unfold modeStep
  split
  · next stM hafter =>
    have hu : (Except.ok stM : Except String FState) = .ok u :=
      afterOn_eq_of_frames hx hy he hafter
    cases hu
    rw [modeEditsRd_eq hA] at h
    rw [modeChange, if_pos h]
  · rfl

#print axioms modeEditsRd_eq
#print axioms modeStep_of_edits


/-- **The landing's mode step is empty** when the reader shows no mode op: the
batch's appended bytes are the landing's own frames, so the step reads the state
the reader agrees with. -/
theorem modeStep_of_rd {A : Rd} {st u : FState} {acts : List Action} {xs ys : List Bytes}
    (hx : appendedTo objFile acts = frames xs) (hy : appendedTo logFile acts = frames ys)
    (he : st.extend xs ys = .ok u) (hA : A.Agrees u) (inp : Input) (ag it : String)
    (h : (modeOpsRd A inp).isEmpty = true) : modeStep st acts inp ag it = [] := by
  apply modeStep_of_edits hx hy he hA inp ag it
  rw [modeEditsRd, List.isEmpty_iff.mp h, editedModes_nil]
  rfl

/-- A prepared landing is accepted only when its exact append payloads and
its immediate retry recognition agree with the virtual new reads. -/
def checked (R : Rd) (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (b : Base) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (extra : ReadCallback) : Option (List Action) :=
  let pr := p4OnRd R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := snapshotObjRd R (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let acts := landWith R inp json ws dir pr.1 on ag it rd pr.2 extra
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(modeEditsRd (result R o) inp).isEmpty then none else
    if RetryRd.find (result R o) ag it b files == some (some o.id) then some acts else none
  else none

set_option maxHeartbeats 2000000 in
theorem checked_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hload : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (b : Base) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (extra : ReadCallback) (oldExtra : Agent.Extra)
    (hx : let pr := p4OnRd R files on
      let o := snapshotObjRd R (mkWorkspaceB pr.1) on ag it rd
      ∀ (u : FState) (c : Change Mochi.Impl.R) (r : Report),
        (result R o).Agrees u → u.Inv → CacheShape u → hotRep u o.id = .ok (u,c,r) →
        extra (result R o) c r = oldExtra u (Thin.storeOfT u) c r)
    (o l : Thunk Bytes) (acts : List Action)
    (hr : checked R inp json ws dir files b on ag it rd extra = some acts) :
    landCheckedOnHKB inp files json ws o l st dir ag it rd b on st.nextChange oldExtra = acts := by
  unfold checked at hr
  dsimp only at hr
  split at hr
  · cases hr
  · next hw =>
    have hw' : wfB (mkWorkspaceB (p4OnRd R files on).1).paths = true := by simpa using hw
    split at hr
    · cases hr
    · next hm =>
      have hm' : ∀ i, on = some i → R.main.contains i = true := by
        intro i hi
        cases on with
        | none => cases hi
        | some j => cases hi; simpa using hm
      split at hr
      · cases hr
      · next hh =>
        have hh' := Bool.eq_false_iff.2 hh
        let pr := p4OnRd R files on
        let obj := snapshotObjRd R (mkWorkspaceB pr.1) on ag it rd
        obtain ⟨u, he, hA, Iu, Cu, hacts⟩ := landWith_sound hload I hR inp json ws dir pr.1 on ag it rd pr.2
          extra oldExtra hw' hm' hh' hx o l
        split at hr
        · next hb =>
          have hb' : appendedTo objFile (landWith R inp json ws dir pr.1 on ag it rd pr.2 extra) = frames [cobjC.enc obj] ∧
              appendedTo logFile (landWith R inp json ws dir pr.1 on ag it rd pr.2 extra) =
                frames ([Record.submit (objHash (cobjC.enc obj)), Record.land obj.id].map (Record.codec Codec.bytes).enc) := by
            simpa only [Bool.and_eq_true, beq_iff_eq] using hb
          split at hr
          · cases hr
          · next hmode =>
          split at hr
          · next hretry =>
            have hretry' : RetryRd.find (result R obj) ag it b files = some (some obj.id) := beq_iff_eq.1 hretry
            have hs := Option.some.inj hr
            have hid : obj.id = st.nextChange := by
              dsimp only [obj]
              rw [snapshotObjRd_eq hR I]
              cases on <;> rfl
            have hprior := RetryRd.find_sound hA (preHint st u st.nextChange) ag it b files (some obj.id) hretry'
            rw [hid] at hprior
            unfold landCheckedOnHKB
            rw [← p4OnRd_eq hR I]
            dsimp only
            rw [hacts, hb'.1, hb'.2]
            change st.extend [cobjC.enc obj]
              ([Record.submit (objHash (cobjC.enc obj)), Record.land obj.id].map (Record.codec Codec.bytes).enc) = .ok u at he
            -- C31-R-modeedits: the guard now carries the EDITED set being empty, which is the
            -- hypothesis `modeStep_of_edits` already wanted; `modeStep_of_rd` was only the
            -- special case that derived it from the unfiltered proposals.
            have hmode0 := modeStep_of_edits hb'.1 hb'.2 he hA inp ag it (by simpa using hmode)
            simp only [hmode0, List.append_nil, List.isEmpty_nil, ite_true, readLog_frames, he,
              hprior, ite_self]
            exact hs
          · cases hr
        · cases hr

end Mochi.Foot.PreviewRd
