import Mochi.Foot.UntouchedRead
import Mochi.Foot.SnapshotPlan

namespace Mochi.Foot.UntouchedRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem snap_none (st : FState) (P : SidePatch) (on : Option ChangeId) (v : FView)
    (W : WorkspaceB) (cid : ChangeId) (ds : List ChangeId) (info : Meta) (next : Nat)
    (rd : List (List String)) :
    (if P.isEmpty then snapG st none on v W cid ds info next rd
     else (v.patchP P).snapshotBA W cid ds info next rd) =
      (v.patchP P).snapshotB W cid ds info next rd := by
  simp only [snapG]
  split
  · next he => rw [FView.patchP_empty v he, snapshotBA_eq]
  · rw [snapshotBA_eq]

theorem head_actions {st : FState} (I : st.Inv) (P : SidePatch) (W : WorkspaceB)
    (ag it : String) (rd : List (List String))
    (hh : st.objs.get (objHash (cobjC.enc
      ((st.headView.patchP P).snapshotB W st.nextChange st.frontier ⟨ag,it⟩ st.nextId rd))) = none) :
    (st.doSnapshotGU P none W none ag it rd).map (·.2) =
      .ok (snapshotActionsRd
        ((st.headView.patchP P).snapshotB W st.nextChange st.frontier ⟨ag,it⟩ st.nextId rd) none) := by
  let o := (st.headView.patchP P).snapshotB W st.nextChange st.frontier ⟨ag,it⟩ st.nextId rd
  let objs : FObjs := ⟨(objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: st.objs.objs⟩
  let s0 : FState := {st with objs}
  have I0 : s0.Inv := I.with_ol objs st.log
  have hid : o.id = s0.nextChange := rfl
  have hd : o.deps = s0.frontier := rfl
  obtain ⟨t,hs⟩ := submit_exists_of_fresh s0 o (by rw [hid]; exact nextChange_fresh I0)
  obtain ⟨u,hl⟩ := snapshot_submit_ready I0 hid hd hs
  have hp := putObj_of_absent st o hh
  change st.objs.putObj cobjC o = some (objHash (cobjC.enc o),objs) at hp
  dsimp only [o,s0] at hp hs hl
  unfold FState.doSnapshotGU
  simp only [pure, Except.pure, bind, Except.bind, snap_none, Option.isNone_none,
    ↓reduceIte, List.cons_append, List.nil_append, hp, hs, hl]
  rfl

theorem on_actions {st : FState} (I : st.Inv) (P : SidePatch) (W : WorkspaceB)
    (i : ChangeId) (hm : st.mainSet.contains i = true) (ag it : String) (rd : List (List String))
    (hh : st.objs.get (objHash (cobjC.enc
      (((st.changeView i).patchP P).snapshotB W st.nextChange [i] ⟨ag,it⟩ st.nextId rd))) = none) :
    (st.doSnapshotGU P none W (some i) ag it rd).map (·.2) =
      .ok (snapshotActionsRd
        (((st.changeView i).patchP P).snapshotB W st.nextChange [i] ⟨ag,it⟩ st.nextId rd) (some i)) := by
  let o := ((st.changeView i).patchP P).snapshotB W st.nextChange [i] ⟨ag,it⟩ st.nextId rd
  let objs : FObjs := ⟨(objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: st.objs.objs⟩
  let s0 : FState := {st with objs}
  have I0 : s0.Inv := I.with_ol objs st.log
  have hid : o.id = s0.nextChange := rfl
  obtain ⟨t,hs⟩ := submit_exists_of_fresh s0 o (by rw [hid]; exact nextChange_fresh I0)
  have hp := putObj_of_absent st o hh
  change st.objs.putObj cobjC o = some (objHash (cobjC.enc o),objs) at hp
  dsimp only [o,s0] at hp hs
  unfold FState.doSnapshotGU
  simp only [hm, ↓reduceIte, pure, Except.pure, bind, Except.bind, snap_none,
    Option.isNone_some, List.append_nil, hp, hs]
  rfl

theorem snapshot_actions {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (P : SidePatch) (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (hm : ∀ i, on = some i → st.mainSet.contains i = true)
    (hh : R.hasObj (objHash (cobjC.enc (snapshot R P W on ag it rd))) = false) :
    (st.doSnapshotGU P none W on ag it rd).map (·.2) =
      .ok (snapshotActionsRd (snapshot R P W on ag it rd) on) := by
  have ha := obj_absent_of_hasObj_false hR _ hh
  rw [snapshot_eq hR I] at ha ⊢
  cases on with
  | none => exact head_actions I P W ag it rd ha
  | some i => exact on_actions I P W i (hm i rfl) ag it rd ha

theorem snapOn_actions {s : FState} {P : SidePatch} {W : WorkspaceB} {on : Option ChangeId}
    {ag it : String} {rd : List (List String)} {acts : List Action}
    (hw : wfB (mkWorkspaceB W).paths = true)
    (hs : (s.doSnapshotGU P none (mkWorkspaceB W) on ag it rd).map (·.2) = .ok acts) :
    snapOnGU P none s W on ag it rd = acts := by
  unfold snapOnGU
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hr : s.doSnapshotGU P none (mkWorkspaceB W) on ag it rd with
  | error e => simp only [hr,Except.map] at hs; cases hs
  | ok x => simp only [hr,Except.map] at hs; exact Except.ok.inj hs

theorem landStore_actions {R : Rd} {s : FState} (I : s.Inv) (hR : R.Agrees s)
    (P : SidePatch) (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (hw : wfB (mkWorkspaceB W).paths = true)
    (hd : ∀ i, on = some i → s.mainSet.contains i = true)
    (hh : R.hasObj (objHash (cobjC.enc (snapshot R P (mkWorkspaceB W) on ag it rd))) = false)
    (ob lb : Thunk Bytes) (dir : String) :
    landStoreOnKGU P none ob lb s W dir ag it rd on s.nextChange =
      PreviewRd.landActions (snapshot R P (mkWorkspaceB W) on ag it rd) on := by
  have hsn := snapOn_actions hw (snapshot_actions hR I P (mkWorkspaceB W) on ag it rd hd hh)
  unfold landStoreOnKGU
  rw [hsn]
  dsimp only
  have hass : snapAppends (snapshotActionsRd (snapshot R P (mkWorkspaceB W) on ag it rd) on) = true := rfl
  simp only [hass,Bool.not_true,Bool.false_eq_true,ite_false]
  cases on with
  | none => rfl
  | some i =>
    let o := snapshot R P (mkWorkspaceB W) (some i) ag it rd
    have hid : o.id = s.nextChange := by dsimp only [o]; rw [snapshot_eq hR I]; rfl
    have hdeps : o.deps = [i] := by dsimp only [o]; rw [snapshot_eq hR I]; rfl
    let objs : FObjs := ⟨(objHash (cobjC.enc o),(cobjC.enc o).toByteArray) :: s.objs.objs⟩
    let s0 : FState := {s with objs}
    have I0 : s0.Inv := I.with_ol objs s.log
    obtain ⟨t,hs⟩ := submit_exists_of_fresh s0 o (by rw [hid]; exact nextChange_fresh I0)
    have F := submit_facts hs
    have hm0 : t.mainSet.contains o.id = false := by rw [F.mainSet,hid]; exact nextChange_not_main I0
    have hd0 : o.deps.all t.mainSet.contains = true := by
      rw [F.mainSet,hdeps]
      simpa using hd i rfl
    obtain ⟨u,hl⟩ := land_exists_of_ready t o.id o F.chg_new hm0 hd0
    have hp := putObj_of_absent s o (obj_absent_of_hasObj_false hR _ hh)
    have he := PreviewRd.extend_submit hp hs
    dsimp only [o] at he
    rw [PreviewRd.after_snapshot]
    simp only [Option.isSome_some,Option.isNone_some,Bool.false_eq_true,ite_false,ite_true,
      List.append_nil,List.map_cons,List.map_nil]
    rw [he]
    dsimp only
    unfold mergeOn
    rw [← hid,FState.land_log,hl]
    rfl

theorem result_ok {ob lb : ByteArray} {s : FState}
    (hl : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    (P : SidePatch) (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (hm : ∀ i, on = some i → R.main.contains i = true)
    (hh : R.hasObj (objHash (cobjC.enc (snapshot R P W on ag it rd))) = false) :
    let o := snapshot R P W on ag it rd
    ∃ u, s.extend [cobjC.enc o]
        ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      (PreviewRd.result R o).Agrees u ∧ u.Inv ∧ CacheShape u ∧
      ∃ ob2 lb2 : ByteArray, FState.loadB ob2 lb2 = .ok u := by
  dsimp only
  apply PreviewRd.result_ok hl I hR _ _ _ _ _ hh
  · rw [snapshot_eq hR I,hR.nextChange]
    cases on <;> rfl
  · intro d hd
    rw [snapshot_eq hR I] at hd
    cases on with
    | none => exact (I.mainSet d).2 ((FState.mem_frontier s d).1 hd).1
    | some i =>
      have he : d = i := List.mem_singleton.1 hd
      subst d
      have hi : s.main.contains i = true := hR.main ▸ hm i rfl
      exact (I.mainSet i).2 (by simpa using hi)
  · rw [snapshot_eq hR I,hR.nextId]
    exact (LandFresh.snapshotB_ids _ _ _ _ _ _ _).1
  · rw [snapshot_eq hR I]
    exact (LandFresh.snapshotB_ids _ _ _ _ _ _ _).2

end Mochi.Foot.UntouchedRd
