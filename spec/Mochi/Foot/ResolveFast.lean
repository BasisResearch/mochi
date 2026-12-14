import Mochi.Foot.ResolveRead
import Mochi.Foot.ResolveSelected
import Mochi.Foot.RefreshEarly

namespace Mochi.Foot.ResolveRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

theorem acts_ready (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (out : List Action)
    (hr : acts R rows inp files ids ws it rd json = some out) :
    ∃ b, (splitPath (wsDir ws)).contains ".mochi" = false ∧ Base.parse inp.base = some b ∧
      RetryRd.find R (wsId ws) (intent it ids) b files = some none := by
  unfold acts at hr
  by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
  · simp only [hd, ite_true] at hr; cases hr
  · simp only [if_neg hd] at hr
    cases hb : Base.parse inp.base with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      simp only [hb] at hr
      cases hp : RetryRd.find R (wsId ws) (intent it ids) b files with
      | none => simp only [hp] at hr; cases hr
      | some ans =>
        cases ans with
        | some i => simp only [hp] at hr; cases hr
        | none => exact ⟨b, Bool.eq_false_iff.2 hd, rfl, hp⟩

def tryResolve (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) :=
  acts R rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json

set_option maxHeartbeats 1000000 in
theorem daemon_resolve_fresh (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (st : FState) (o l : ByteArray) (inp : InputB) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (b : Base)
    (hg : (prov && hotGate st) = true)
    (hd : (splitPath (wsDir ws)).contains ".mochi" = false)
    (hb : Base.parse inp.base.toList = some b)
    (hp : priorLandingW st (preKH none st) (wsId ws) (intent it ids) b (WorkspaceB.toW inp.files) = none) :
    daemonPlan prov (some rows) now (.agent (.resolve ids ws it rd j) inp) ⟨o,l,.ok st⟩ =
      actionsPlan (runAOnGRK true rows (.resolve ids ws it rd j) {inp.toInput with now}
        ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st) := by
  have hg' : prov = true ∧ hotGate st = true := by simpa only [Bool.and_eq_true] using hg
  obtain ⟨hprov, hgate⟩ := hg'
  subst prov
  simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP,
    planOnBRR, agentOnBRR, runAOnGRR, ReqB.toReq, InputB.toInput, Mochi.Remote.bl,
    WorkspaceB.toW, BA.toList_eq, actionsPlan, refreshSides, ACmd.json, intent]

set_option maxHeartbeats 1000000 in
theorem tryResolve_sound {R : Rd} {st : FState} {o l : ByteArray}
    (hload : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB) (out : List Action)
    (hg : (prov && readGate R) = true)
    (hr : tryResolve R rows now ids ws it rd json inp = some out) :
    daemonPlan prov (some rows) now (.agent (.resolve ids ws it rd json) inp) ⟨o,l,.ok st⟩ = actionsPlan out := by
  obtain ⟨b, hd, hb, hp⟩ := acts_ready R rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json out hr
  have hb' : Base.parse inp.base.toList = some b := hb
  have hprior := RetryRd.find_sound hR (preKH none st) (wsId ws) (intent it ids) b inp.files none hp
  rw [priorLandingWB_eq] at hprior
  rw [daemon_resolve_fresh prov rows now st o l inp ids ws it rd json b
    (by simpa only [readGate_eq hR] using hg) hd hb' hprior]
  have hs := acts_sound hload I hR rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json
    ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ out hr
  have hi : ({ {PreviewRd.replyInput inp with now} with files := WorkspaceB.toW inp.files } : Input) =
      {inp.toInput with now} := by
    simp only [PreviewRd.replyInput_eq, InputB.toInput, WorkspaceB.toW, Mochi.Remote.bl, BA.toList_eq]
  rw [hi] at hs
  rw [hs]

end Mochi.Foot.ResolveRd
