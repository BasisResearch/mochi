import Mochi.Foot.RefreshResult
import Mochi.Foot.SnapshotPlan

namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def single (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : ChangeId) : Option (List Action) :=
  if !R.main.contains n then none else
  if !wfB (mkWorkspaceB files).paths then none else
  if !((undecidedRd R (some n) []).isEmpty && (undecidedRd R (some h) []).isEmpty) then none else
  let o := snapshotObjRd R (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  some (match ReportRd.report A o.id with
    | .error e => failA json e
    | .ok (c, r) => readResult rows inp files json ws R A n h c r)

set_option maxHeartbeats 1000000 in
/-- The clean one-head continuation previews exactly the old temporary
snapshot/merge, using only the read overlay. All uncommon branches explicitly
return none for the caller's existing compatibility path. -/
theorem single_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hload : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : ChangeId) (o l : Thunk Bytes) (acts : List Action)
    (hr : single R rows inp files json ws n h = some acts) :
    refreshOnFIK (itemsC rows) hotRep {inp with files := files.toW} json ws o l st n h = acts := by
  unfold single at hr
  split at hr
  · cases hr
  · next hn =>
    have hmR : R.main.contains n = true := by simpa using hn
    have hm : st.mainSet.contains n = true := by
      rw [← readMainHas_eq hR I]
      exact hmR
    split at hr
    · cases hr
    · next hw =>
      have hw' : wfB (mkWorkspaceB files).paths = true := by simpa using hw
      split at hr
      · cases hr
      · next hus =>
        have hus' : (undecidedRd R (some n) []).isEmpty = true ∧
            (undecidedRd R (some h) []).isEmpty = true := by simpa using hus
        have un : undecided st (some n) [] = [] := by
          have q := hus'.1
          rw [undecidedRd_eq hR I] at q
          exact List.isEmpty_iff.1 q
        have uh : undecided st (some h) [] = [] := by
          have q := hus'.2
          rw [undecidedRd_eq hR I] at q
          exact List.isEmpty_iff.1 q
        dsimp only at hr
        split at hr
        · cases hr
        · next hh =>
          let obj := snapshotObjRd R (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
          have hh' : R.hasObj (objHash (cobjC.enc obj)) = false := Bool.eq_false_iff.2 hh
          obtain ⟨u, he, hA, Iu, Cu, ob2, lb2, hlu⟩ :=
            PreviewRd.snapshot_result_ok hload I hR (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
              (by intro i hi; cases hi; exact hmR) hh'
          have hid : obj.id = st.nextChange := by
            dsimp only [obj]
            rw [snapshotObjRd_eq hR I]
            rfl
          have hsa := PreviewRd.landStore_actions I hR files (some n) (wsId ws) "refresh" [] hw'
            (by intro i hi; cases hi; exact hm) hh' o l (wsDir ws)
          unfold refreshOnFIK
          simp only [un, uh, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
          rw [← landStoreOnKB_eq o l st files, hsa]
          have happ : snapAppends ((PreviewRd.landActions obj (some n)).take 3) = true := rfl
          change _ = acts
          dsimp only [obj] at happ
          simp only [happ, Bool.not_true, Bool.false_eq_true, ite_false]
          unfold reportAfterK
          rw [PreviewRd.after_landActions, he]
          rw [← hid]
          have hrep := ReportRd.report_eq hA Iu Cu obj.id
          change some (match ReportRd.report (PreviewRd.result R obj) obj.id with
            | .error e => failA json e
            | .ok (c, r) => readResult rows inp files json ws R (PreviewRd.result R obj) n h c r) = some acts at hr
          rw [hrep] at hr
          cases hp : hotRep u obj.id with
          | error e =>
            simp only [hp, Except.map] at hr ⊢
            exact Option.some.inj hr
          | ok x =>
            obtain ⟨u', c, r⟩ := x
            have hu' := PreviewRd.hotRep_state hp
            subst u'
            simp only [hp, Except.map] at hr ⊢
            have hfmt := readResult_eq hR I hA Iu rows {inp with files := files.toW} files rfl
              json ws n h c r
            change stateResult rows {inp with files := files.toW} json ws st u n h c r = acts
            exact hfmt.symm.trans (Option.some.inj hr)

end Mochi.Foot.RefreshRd
