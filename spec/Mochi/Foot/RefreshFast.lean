import Mochi.Foot.RefreshSingle
import Mochi.Foot.RefreshEarly

namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem single_ready (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : ChangeId) (acts : List Action)
    (hr : single R rows inp files json ws n h = some acts) :
    R.main.contains n = true ∧ undecidedRd R (some n) [] = [] ∧ undecidedRd R (some h) [] = [] := by
  unfold single at hr
  split at hr
  · cases hr
  · next hm =>
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · next hu =>
        have hq : (undecidedRd R (some n) []).isEmpty = true ∧
            (undecidedRd R (some h) []).isEmpty = true := by simpa using hu
        exact ⟨by simpa using hm, List.isEmpty_iff.1 hq.1, List.isEmpty_iff.1 hq.2⟩

def tryRefresh (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) : Option (List Action) :=
  if (splitPath (wsDir ws)).contains ".mochi" then none else
  match Base.parse inp.base.toList with
  | some (.change n) =>
    match frontierRd R with
    | [h] => single R rows {PreviewRd.replyInput inp with now} inp.files json ws n h
    | _ => none
  | _ => none

set_option maxHeartbeats 1000000 in
theorem daemon_refresh_single (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (st : FState) (o l : ByteArray) (inp : InputB) (ws : String) (j : Bool) (n h : ChangeId)
    (hg : (prov && hotGate st) = true)
    (hd : (splitPath (wsDir ws)).contains ".mochi" = false)
    (hb : Base.parse inp.base.toList = some (.change n))
    (hn : st.mainSet.contains n = true) (hf : st.frontier = [h])
    (hu : undecided st (some h) [] = []) :
    daemonPlan prov (some rows) now (.agent (.refresh ws j) inp) ⟨o,l,.ok st⟩ =
      actionsPlan (refreshOnFIK (itemsC rows) hotRep {inp.toInput with now} j ws
        ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st n h) := by
  have hg' : prov = true ∧ hotGate st = true := by simpa only [Bool.and_eq_true] using hg
  have hp := hg'.1
  have hgate := hg'.2
  subst prov
  simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
    planOnBRR, agentOnBRR, runAOnGRR, runAOnGRK, runAOnGIK, runAOnGHK,
    refreshActsOnRK, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
    actionsPlan, refreshSides, refreshTarget, ACmd.json]

set_option maxHeartbeats 1000000 in
theorem tryRefresh_sound {R : Rd} {st : FState} {o l : ByteArray}
    (hload : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (acts : List Action)
    (hg : (prov && readGate R) = true)
    (hr : tryRefresh R rows now ws json inp = some acts) :
    daemonPlan prov (some rows) now (.agent (.refresh ws json) inp) ⟨o,l,.ok st⟩ = actionsPlan acts := by
  unfold tryRefresh at hr
  split at hr
  · cases hr
  · next hd =>
    have hd' : (splitPath (wsDir ws)).contains ".mochi" = false := Bool.eq_false_iff.2 hd
    cases hb : Base.parse inp.base.toList with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      cases b with
      | head ds => simp only [hb] at hr; cases hr
      | change n =>
        simp only [hb] at hr
        cases hf : frontierRd R with
        | nil => simp only [hf] at hr; cases hr
        | cons h hs =>
          cases hs with
          | cons k ks => simp only [hf] at hr; cases hr
          | nil =>
            simp only [hf] at hr
            obtain ⟨hn, un, uh⟩ := single_ready R rows {PreviewRd.replyInput inp with now} inp.files json ws n h acts hr
            have hm : st.mainSet.contains n = true := by rw [← readMainHas_eq hR I]; exact hn
            have hfr : st.frontier = [h] := (frontierRd_eq hR).symm.trans hf
            have hu : undecided st (some h) [] = [] := by simpa only [undecidedRd_eq hR I] using uh
            rw [daemon_refresh_single prov rows now st o l inp ws json n h
              (by simpa only [readGate_eq hR] using hg) hd' hb hm hfr hu]
            have hs := single_sound hload I hR rows {PreviewRd.replyInput inp with now} inp.files json ws n h
              ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ acts hr
            have hi : ({ {PreviewRd.replyInput inp with now} with files := WorkspaceB.toW inp.files } : Input) =
                {inp.toInput with now} := by
              simp only [PreviewRd.replyInput_eq, InputB.toInput, WorkspaceB.toW, Mochi.Remote.bl, BA.toList_eq]
            rw [hi] at hs
            rw [hs]

end Mochi.Foot.RefreshRd
