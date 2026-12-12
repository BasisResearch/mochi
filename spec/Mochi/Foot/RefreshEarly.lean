import Mochi.Foot.Reads
import Mochi.Foot.LandRead
import Mochi.Foot.PreviewRead

namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- Failures determined before a refresh or resolve needs the workspace
contents. Returning none continues with the command's remaining checks. -/
def early (R : Rd) (cmd : ACmd) (base : Bytes) : Option (List Action) :=
  match cmd with
  | .refresh ws j =>
    let dir := wsDir ws
    if (splitPath dir).contains ".mochi" then some (failA j "a workspace cannot be inside .mochi") else
    match Base.parse base with
    | none => some (failA j s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)")
    | some (.head _) => some (failA j "refresh needs a workspace based on a landed change; make a new workspace")
    | some (.change n) =>
      if !R.main.contains n then some (failA j s!"change {n} has not landed") else none
  | .resolve _ ws _ _ j =>
    let dir := wsDir ws
    if (splitPath dir).contains ".mochi" then some (failA j "a workspace cannot be inside .mochi") else
    match Base.parse base with
    | none => some (failA j s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)")
    | some _ => none
  | _ => none

theorem endsOk_failA (j : Bool) (e : String) : endsOk (failA j e) = false := by
  cases j <;> rfl

theorem batch_fail (j : Bool) (e : String) : Crash.batchOf (failA j e) = (none, failA j e) := by
  cases j <;> rfl

theorem client_fail (j : Bool) (e : String) : (failA j e).filter clientSide = failA j e := by
  cases j <;> rfl

set_option maxHeartbeats 1000000 in
theorem prefix_sound {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (cmd : ACmd) (inp : InputB) (o l : ByteArray) (acts : List Action)
    (hr : early R cmd inp.base.toList = some acts) :
    daemonPlan prov rows now (.agent cmd inp) ⟨o,l,.ok st⟩ = actionsPlan acts := by
  have hm : (fun i => R.main.contains i) = st.mainSet.contains := by
    funext i
    apply Bool.eq_iff_iff.2
    rw [hR.main]
    simpa using (I.mainSet i).symm
  cases cmd <;> simp only [early] at hr
  all_goals try cases hr
  case refresh ws j =>
    have step : ∀ (hg : Bool), retryFixKP hg rows none (.refresh ws j)
        {inp.toInput with now} ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st = none := by
      intro hg; cases hg <;> rfl
    split at hr
    · next hd =>
      cases hr
      cases rows <;> cases hg : (prov && hotGate st) <;>
        simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
          planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
          runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, refreshActsOnIK, refreshActsOnRK,
          refreshActsOnHK, refreshActsOn, refreshActs, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
          ACmd.json, hg, hd, actionsPlan, refreshSides, endsOk_failA, batch_fail, client_fail]
    · next hd =>
      cases hb : Base.parse inp.base.toList with
      | none =>
        simp only [hb] at hr
        cases hr
        cases rows <;> cases hg : (prov && hotGate st) <;>
          simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
            planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
            runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, refreshActsOnIK, refreshActsOnRK,
            refreshActsOnHK, refreshActsOn, refreshActs, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
            ACmd.json, hg, hd, hb, BA.toList_eq, actionsPlan, refreshSides, endsOk_failA, batch_fail, client_fail]
      | some b =>
        cases b with
        | head ds =>
          simp only [hb] at hr
          cases hr
          cases rows <;> cases hg : (prov && hotGate st) <;>
            simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
              planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
              runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, refreshActsOnIK, refreshActsOnRK,
              refreshActsOnHK, refreshActsOn, refreshActs, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
              ACmd.json, hg, hd, hb, BA.toList_eq, actionsPlan, refreshSides, endsOk_failA, batch_fail, client_fail]
        | change n =>
          simp only [hb] at hr
          split at hr
          · next hn =>
            have hn' : (!st.mainSet.contains n) = true := by simpa only [hm] using hn
            cases hr
            cases rows <;> cases hg : (prov && hotGate st) <;>
              simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
                planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
                runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, refreshActsOnIK, refreshActsOnRK,
                refreshActsOnHK, refreshActsOn, refreshActs, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
                ACmd.json, hg, hd, hb, hn', BA.toList_eq, actionsPlan, refreshSides, endsOk_failA, batch_fail, client_fail]
          · cases hr
  case resolve ids ws it rd j =>
    split at hr
    · next hd =>
      cases hr
      cases rows <;> cases hg : (prov && hotGate st) <;>
        simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
          planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
          runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
          ACmd.json, hg, hd, actionsPlan, refreshSides]
    · next hd =>
      split at hr
      · next hb =>
        cases hr
        cases rows <;> cases hg : (prov && hotGate st) <;>
          simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
            planOnBRR, planOnBH, agentOnBRR, agentOnBH, runAOnGRR, runAOnGRK,
            runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
            ACmd.json, hg, hd, hb, BA.toList_eq, actionsPlan, refreshSides]
      · cases hr

end Mochi.Foot.RefreshRd
