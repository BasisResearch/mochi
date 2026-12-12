import Mochi.Foot.PreviewRead

namespace Mochi.Foot.PreviewRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem unframe_frames (xs : List Bytes) : unframeExact (frames xs) = some xs := by
  simp [unframeExact, readLog_frames]

def landActions (o : CObj) (on : Option ChangeId) : List Action :=
  snapshotActionsRd o on ++ if on.isSome then
    [.append logFile (writeRecords Codec.bytes [.land o.id]), say s!"change {o.id} landed\n"] else []

theorem landActions_head (o : CObj) : landActions o none = snapshotActionsRd o none := by
  simp only [landActions, Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil]

theorem after_snapshot (s : FState) (o : CObj) (on : Option ChangeId) :
    afterOn s (snapshotActionsRd o on) =
      some (s.extend [cobjC.enc o]
        (([Record.submit (objHash (cobjC.enc o))] ++
          (if on.isNone then [Record.land o.id] else [])).map (Record.codec Codec.bytes).enc)) := by
  have ho : appendedTo objFile (snapshotActionsRd o on) = frames [cobjC.enc o] := by
    simp [snapshotActionsRd, appendedTo, objFile, logFile, say, frames]
  have hl : appendedTo logFile (snapshotActionsRd o on) =
      frames (([Record.submit (objHash (cobjC.enc o))] ++
          (if on.isNone then [Record.land o.id] else [])).map (Record.codec Codec.bytes).enc) := by
    simp [snapshotActionsRd, appendedTo, objFile, logFile, say, writeRecords]
  rw [afterOn]
  have ha : appendsOnly (snapshotActionsRd o on) = true := rfl
  rw [ha, if_pos rfl, ho, hl, unframe_frames, unframe_frames]

theorem after_landActions (s : FState) (o : CObj) (on : Option ChangeId) :
    afterOn s (landActions o on) =
      some (s.extend [cobjC.enc o]
        ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc)) := by
  cases on with
  | none => simpa only [landActions_head, Option.isNone_none, ↓reduceIte, List.cons_append,
      List.nil_append] using after_snapshot s o none
  | some i =>
    have ho : appendedTo objFile (landActions o (some i)) = frames [cobjC.enc o] := by
      simp [landActions, snapshotActionsRd, appendedTo, objFile, logFile, say, frames]
    have hl : appendedTo logFile (landActions o (some i)) =
        frames ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc) := by
      simp [landActions, snapshotActionsRd, appendedTo, objFile, logFile, say, writeRecords, frames]
    rw [afterOn]
    have ha : appendsOnly (landActions o (some i)) = true := rfl
    rw [ha, if_pos rfl, ho, hl, unframe_frames, unframe_frames]

theorem extend_submit {s t : FState} {o : CObj} {h : Cli.Hash} {objs : FObjs}
    (hp : s.objs.putObj cobjC o = some (h, objs))
    (hs : ({ s with objs } : FState).submit o = some t) :
    s.extend [cobjC.enc o] [(Record.codec Codec.bytes).enc (Record.submit h)] =
      .ok ({ t with log := s.log ++ [.submit h] } : FState) := by
  have hg := FObjs.getObj_putObj cobjC hp
  change FObjs.put (cobjC.enc o) s.objs = some (h, objs) at hp
  unfold FState.extend
  simp only [List.foldlM_cons, List.foldlM_nil, hp, Option.map_some, pure,
    bind, Option.bind, List.mapM_cons, List.mapM_nil, Codec.decode_encode]
  simp only [FState.replay, hg, hs, pure, Except.pure, bind, Except.bind,
    List.append_assoc, List.cons_append, List.nil_append]

theorem snapOn_actions {s : FState} {W : WorkspaceB} {on : Option ChangeId}
    {ag it : String} {rd : List (List String)} {acts : List Action}
    (hw : wfB (mkWorkspaceB W).paths = true)
    (hs : (s.doSnapshotB (mkWorkspaceB W) on ag it rd).map (·.2) = .ok acts) :
    snapOnB s W on ag it rd = acts := by
  unfold snapOnB
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hr : s.doSnapshotB (mkWorkspaceB W) on ag it rd with
  | error e => simp only [hr, Except.map] at hs; cases hs
  | ok x => simp only [hr, Except.map] at hs; exact Except.ok.inj hs

theorem landStore_actions {R : Rd} {s : FState} (I : s.Inv) (hR : R.Agrees s)
    (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (hw : wfB (mkWorkspaceB W).paths = true)
    (hd : ∀ i, on = some i → s.mainSet.contains i = true)
    (hh : R.hasObj (objHash (cobjC.enc (snapshotObjRd R (mkWorkspaceB W) on ag it rd))) = false)
    (ob lb : Thunk Bytes) (dir : String) :
    landStoreOnKB ob lb s W dir ag it rd on s.nextChange =
      landActions (snapshotObjRd R (mkWorkspaceB W) on ag it rd) on := by
  have hmain (i : ChangeId) : R.main.contains i = s.mainSet.contains i := by
    apply Bool.eq_iff_iff.2
    rw [hR.main]
    simpa using (I.mainSet i).symm
  have hm : on.any (fun i => !R.main.contains i) = false := by
    cases on with
    | none => rfl
    | some i =>
      simp only [Option.any]
      rw [hmain, hd i rfl]
      rfl
  have ha := trySnapshotActionsRd_sound hR I (mkWorkspaceB W) on ag it rd
    (.ok (snapshotActionsRd (snapshotObjRd R (mkWorkspaceB W) on ag it rd) on)) (by
      simp only [trySnapshotActionsRd, hm, Bool.false_eq_true, ite_false, hh])
  have hsn := snapOn_actions hw ha
  unfold landStoreOnKB
  rw [hsn]
  dsimp only
  have hass : snapAppends (snapshotActionsRd (snapshotObjRd R (mkWorkspaceB W) on ag it rd) on) = true := rfl
  simp only [hass, Bool.not_true, Bool.false_eq_true, ite_false]
  cases on with
  | none => rfl
  | some i =>
    let o := snapshotObjRd R (mkWorkspaceB W) (some i) ag it rd
    have hid : o.id = s.nextChange := by dsimp only [o]; rw [snapshotObjRd_eq hR I]; rfl
    have hdeps : o.deps = [i] := by dsimp only [o]; rw [snapshotObjRd_eq hR I]; rfl
    let objs : FObjs := ⟨(objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: s.objs.objs⟩
    let s0 : FState := {s with objs}
    have I0 : s0.Inv := I.with_ol objs s.log
    obtain ⟨t, hs⟩ := submit_exists_of_fresh s0 o (by rw [hid]; exact nextChange_fresh I0)
    have facts := submit_facts hs
    have hc : t.changes[o.id]? = some o := facts.chg_new
    have hm0 : t.mainSet.contains o.id = false := by rw [facts.mainSet, hid]; exact nextChange_not_main I0
    have hd0 : o.deps.all t.mainSet.contains = true := by
      rw [facts.mainSet, hdeps]
      simpa using hd i rfl
    obtain ⟨u, hl⟩ := land_exists_of_ready t o.id o hc hm0 hd0
    have hp := putObj_of_absent s o (obj_absent_of_hasObj_false hR _ hh)
    have he := extend_submit hp hs
    dsimp only [o] at he
    rw [after_snapshot]
    simp only [Option.isSome_some, Option.isNone_some, Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.map_cons, List.map_nil]
    rw [he]
    dsimp only
    unfold mergeOn
    rw [← hid, FState.land_log, hl]
    rfl

end Mochi.Foot.PreviewRd
