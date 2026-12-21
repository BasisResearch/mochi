import Mochi.Foot.UntouchedSnapshot
import Mochi.Foot.UntouchedRetry

namespace Mochi.Foot.UntouchedRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.PreviewRd

set_option maxHeartbeats 1500000 in
theorem landResult_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (dropped : List (List String × String))
    (extra : PreviewRd.ReadCallback) (oldExtra : Agent.Extra)
    (hw : wfB (mkWorkspaceB W).paths = true)
    (hm : ∀ i, on = some i → R.main.contains i = true)
    (hh : R.hasObj (objHash (cobjC.enc (snapshot R P (mkWorkspaceB W) on ag it rd))) = false)
    (hx : let o := snapshot R P (mkWorkspaceB W) on ag it rd
      ∀ (u : FState) (c : Change Mochi.Impl.R) (r : Report),
        (PreviewRd.result R o).Agrees u → u.Inv → CacheShape u → hotRep u o.id = .ok (u,c,r) →
        extra (PreviewRd.result R o) c r = oldExtra u (Thin.storeOfT u) c r)
    (o l : Thunk Bytes) :
    let obj := snapshot R P (mkWorkspaceB W) on ag it rd
    ∃ u, st.extend [cobjC.enc obj]
          ([Record.submit (objHash (cobjC.enc obj)),Record.land obj.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      (PreviewRd.result R obj).Agrees u ∧ u.Inv ∧ CacheShape u ∧
      landWithOnHKGU P none inp json ws o l st dir ag it rd on st.nextChange oldExtra (W,dropped) =
        PreviewRd.landResultKeys (cache.add obj) (PreviewRd.result R obj) obj inp json ws dir on dropped extra := by
  dsimp only
  let obj := snapshot R P (mkWorkspaceB W) on ag it rd
  obtain ⟨u,he,hA,Iu,Cu,ob2,lb2,hlu⟩ := result_ok hl I hR P (mkWorkspaceB W) on ag it rd hm hh
  refine ⟨u,he,hA,Iu,Cu,?_⟩
  have hm' : ∀ i, on = some i → st.mainSet.contains i = true := by
    intro i hi
    apply (I.mainSet i).2
    have hm : st.main.contains i = true := by rw [← hR.main]; exact hm i hi
    simpa using hm
  have hsa := landStore_actions I hR P W on ag it rd hw hm' hh o l dir
  have hid : obj.id = st.nextChange := by
    dsimp only [obj]
    rw [snapshot_eq hR I]
    cases on <;> rfl
  unfold landWithOnHKGU PreviewRd.landResultKeys
  dsimp only
  rw [hsa]
  have happ : snapAppends ((PreviewRd.landActions obj on).take 3) = true := by cases on <;> rfl
  dsimp only [obj] at happ
  simp only [happ,Bool.not_true,Bool.false_eq_true,ite_false]
  rw [PreviewRd.after_landActions,he,← hid]
  have hv := cache.add_result_valid R hc obj
  rw [ReportRd.reportKeys_eq (cache.add obj) (PreviewRd.result R obj) hv,
    ReportRd.report_eq hA Iu Cu obj.id]
  have H2 (o : CObj) := PreviewRd.replyDirectKeys_eq (cache.add o) (PreviewRd.result R o)
    (cache.add_result_valid R hc o)
  simp only [H2]
  change noOut json (PreviewRd.landActions obj on) ++
      landReplyOfO inp json ws dir obj.id oldExtra dropped false (hotRep u obj.id) =
    noOut json (PreviewRd.landActions obj on) ++
      (match (hotRep u obj.id).map (fun (_,c,r) => (c,r)) with
      | .error e => failA json e
      | .ok (c,r) => replyDirect (PreviewRd.result R obj) inp json ws dir obj.id
          (extra (PreviewRd.result R obj)) dropped false c r)
  cases hp : hotRep u obj.id with
  | error e => rfl
  | ok x =>
    obtain ⟨u',c,r⟩ := x
    have hu' := hotRep_state hp
    subst u'
    have hf := replyDirect_eq hA Iu inp json ws dir obj.id (extra (PreviewRd.result R obj)) dropped false c r
    have hx' := PreviewRd.reply_congr inp json ws dir obj.id oldExtra
      (extraOf (extra (PreviewRd.result R obj))) dropped false u c r
      (hx u c r hA Iu Cu hp).symm
    dsimp only [Except.map]
    exact congrArg (fun xs => noOut json (PreviewRd.landActions obj on) ++ xs) (hx'.trans hf.symm)

/-- The same append and immediate-retry certificates as the old native path,
now for the accepted untouched-file snapshot and lenient retry semantics. -/
def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) : Option (List Action) :=
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := snapshotTab tab R P (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  let added := cache.add o
  let acts := PreviewRd.landResultKeys added A o inp json ws dir on pr.2 extra
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if retry added A ag it b files == some (some o.id) then some acts else none
  else none

set_option maxHeartbeats 2000000 in
theorem checked_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) (oldExtra : Agent.Extra)
    (hx : let o := snapshot R P (mkWorkspaceB pr.1) on ag it rd
      ∀ (u : FState) (c : Change Mochi.Impl.R) (r : Report),
        (PreviewRd.result R o).Agrees u → u.Inv → CacheShape u → hotRep u o.id = .ok (u,c,r) →
        extra (PreviewRd.result R o) c r = oldExtra u (Thin.storeOfT u) c r)
    (o l : Thunk Bytes) (acts : List Action)
    (hr : checked tab cache R P inp json ws dir files pr b on ag it rd extra = some acts) :
    landCheckedOnHKGU P none inp files json ws o l st pr dir ag it rd b on st.nextChange oldExtra = acts := by
  unfold checked at hr
  rw [snapshotTab_eq tab I hR ht] at hr
  dsimp only at hr
  split at hr
  · cases hr
  · next hw =>
    have hw' : wfB (mkWorkspaceB pr.1).paths = true := by simpa using hw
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
        let obj := snapshot R P (mkWorkspaceB pr.1) on ag it rd
        obtain ⟨u,he,hA,Iu,Cu,hacts⟩ := landResult_sound hl I hR cache hc P inp json ws dir pr.1 on ag it rd pr.2
          extra oldExtra hw' hm' hh' hx o l
        split at hr
        · next hb =>
          have hb' : appendedTo objFile
                (PreviewRd.landResultKeys (cache.add obj) (PreviewRd.result R obj) obj inp json ws dir on pr.2 extra) = frames [cobjC.enc obj] ∧
              appendedTo logFile
                (PreviewRd.landResultKeys (cache.add obj) (PreviewRd.result R obj) obj inp json ws dir on pr.2 extra) =
                frames ([Record.submit (objHash (cobjC.enc obj)),Record.land obj.id].map (Record.codec Codec.bytes).enc) := by
            simpa only [Bool.and_eq_true,beq_iff_eq] using hb
          split at hr
          · cases hr
          · next hmode =>
          split at hr
          · next hretry =>
            have hretry' : retry (cache.add obj) (PreviewRd.result R obj) ag it b files = some (some obj.id) :=
              beq_iff_eq.1 hretry
            have hs := Option.some.inj hr
            have hid : obj.id = st.nextChange := by
              dsimp only [obj]
              rw [snapshot_eq hR I]
              cases on <;> rfl
            have hprior := retry_sound hA Iu (cache.add obj) (cache.add_result_valid R hc obj)
              (preHint st u st.nextChange) ag it b files (some obj.id) hretry'
            rw [hid] at hprior
            unfold landCheckedOnHKGU
            dsimp only
            rw [hacts,hb'.1,hb'.2]
            change st.extend [cobjC.enc obj]
              ([Record.submit (objHash (cobjC.enc obj)),Record.land obj.id].map (Record.codec Codec.bytes).enc) = .ok u at he
            have hmode0 := PreviewRd.modeStep_of_edits hb'.1 hb'.2 he hA inp ag it (by simpa using hmode)
            rw [show (obj : CObj) = snapshot R P (mkWorkspaceB pr.1) on ag it rd from rfl] at hmode0
            simp only [hmode0,List.append_nil,List.isEmpty_nil,ite_true,readLog_frames,he,hprior,
              ite_self]
            exact hs
          · cases hr
        · cases hr

end Mochi.Foot.UntouchedRd
