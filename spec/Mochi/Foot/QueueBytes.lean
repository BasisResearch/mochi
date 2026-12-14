import Mochi.Foot.Reads
import Mochi.Remote.PlanTU
import Mochi.Remote.ReplanViewsU

/-! Claim/release retain native store bytes and read only Lean file contents.
The final equalities include the memo and all error paths, without invariants. -/
namespace Mochi.Foot.QueueBytes
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def queueLean (st : FState) : List (String × DeclFact × Option String) :=
  (obligations (textFacts ⟨[],readLeanFiles (ReadView.of st.headView)⟩)).map fun (k,d) =>
    (k,d,holder (storeOf st) (mainOf st) k)

theorem queueLean_eq (st : FState) : queueLean st = queue st := by
  unfold queueLean queue
  rw [readLeanFiles_eq,textFacts_filter_lean]
  rfl

def claimB (inp : Input) (json : Bool) (ob lb : ByteArray) (st : FState) (o ws : String) : List Action :=
  claimQueueB inp json ob lb (queueLean st) o ws

theorem claimB_eq (inp json ob lb st o ws) :
    claimB inp json ob lb st o ws = claimActs inp json ob.toList lb.toList st o ws := by
  rw [claimB,queueLean_eq,claimQueueB_eq]
  rfl

def releaseB (inp : Input) (json : Bool) (ob lb : ByteArray) (st : FState) (o ws : String) : List Action :=
  releaseQueueB inp json ob lb (queueLean st) o ws

theorem releaseB_eq (inp json ob lb st o ws) :
    releaseB inp json ob lb st o ws = releaseActs inp json ob.toList lb.toList st o ws := by
  rw [releaseB,queueLean_eq,releaseQueueB_eq]
  rfl

def plan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan :=
  match req,S.st with
  | .agent (.claim o ws j) inp,.ok st =>
    actionsPlan (claimB {inp.toInput with now} j S.bytes S.l st o (wsId ws))
  | .agent (.release o ws j) inp,.ok st =>
    actionsPlan (releaseB {inp.toInput with now} j S.bytes S.l st o (wsId ws))
  | _,_ => mkOfResolveCTU prov rows kept tab now req S

set_option maxHeartbeats 1000000 in
theorem plan_eq (prov rows kept tab now req S) :
    plan prov rows kept tab now req S = mkOfResolveCTU prov rows kept tab now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    all_goals
      cases hs : S.st with
      | error e => simp only [plan,hs]
      | ok st =>
        cases rows <;> cases hg : prov && hotGate st <;>
          simp only [plan,hs,claimB_eq,releaseB_eq,mkOfResolveCTU,mkOfGTU,
            planOnXKPT,fixPlanKPT,retryFixKP,retryFix,planOnBRRT,agentOnBRRT,planOnBHT,agentOnBHT,
            runAOnGRR,runAOnGRK,runAOnGIK,runAOnGHK,runAOnFK,runAOnRest,runAOn,
            refreshSides,ReqB.toReq,InputB.toInput,ACmd.json,hg,Thunk.get,actionsPlan,
            Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false]

def memoPlan (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanViews.Memo :=
  match req with
  | .agent (.claim ..) _ | .agent (.release ..) _ => (RepairGate.guardB req S (plan prov rows kept tab now req S),m)
  | _ => ReplanViewsLoaded.guardedU m prov rows kept tab now req S

set_option maxHeartbeats 1000000 in
theorem memoPlan_eq (m prov rows kept tab now req S) :
    memoPlan m prov rows kept tab now req S = ReplanViewsLoaded.guardedU m prov rows kept tab now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    all_goals
      cases hs : S.st <;> cases prov <;> cases rows <;>
        simp only [memoPlan,plan_eq,ReplanViewsLoaded.guardedU,ReplanViews.guardedU,
          ReplanViews.keys,ReplanViews.warm,hs,ReplanPrepared.mkU,ReplanMemo.mk,
          TreeGuardMemo.guard,TreeGate.checkedReqB,TreeGate.checkedReq,TextGate.checked,
          RepairGate.guardB,RepairGate.guard,Bool.false_eq_true,ite_false,ite_true]
    all_goals rfl

end Mochi.Foot.QueueBytes
