import Mochi.Hot.LoadedStatus
import Mochi.Remote.ReplanMemo
import Mochi.Remote.ReplanCache

namespace Mochi.Remote.LoadedStatus
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def plan (json : Bool) (ws : String) (inp : InputB) (S : SnapT) : Plan :=
  ReplanMemo.actsPlan (match S.st with
    | .error e => failA json e
    | .ok st => Agent.LoadedStatus.run json ws inp st)

theorem plan_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (tab : Option TabI) (now : Nat) (j : Bool) (ws : String) (inp : InputB) (S : SnapT) :
    plan j ws inp S = mkOfResolveCT prov rows kept tab now (.agent (.status ws j) inp) S := by
  cases hs : S.st with
  | error e =>
    cases rows <;> simp only [plan, ReplanMemo.actsPlan, mkOfResolveCT, mkOfGT,
      ReqB.toReq, planOnXKPT, fixPlanKPT, hs, planOnBHT, planOnBRRT, agentOnBHT,
      agentOnBRRT, ACmd.json] <;> rfl
  | ok st =>
    cases hh : (prov && hotGate st) <;> cases rows <;>
    simp only [plan, Agent.LoadedStatus.run_eq, ReplanMemo.actsPlan, mkOfResolveCT,
      mkOfGT, ReqB.toReq, planOnXKPT, fixPlanKPT, hs, retryFixKP, retryFix,
      planOnBHT, planOnBRRT, agentOnBHT, agentOnBRRT, runAOnGRR, runAOnGRK,
      runAOnGIK, runAOnGHK, runAOnFK, runAOnRest, runAOn, refreshSides, ACmd.json,
      hh, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl

def memo (m : ReplanAlign.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanAlign.Memo :=
  match req with
  | .agent (.status ws j) inp => (RepairGate.guardB req S (plan j ws inp S), m)
  | _ => ReplanMemo.guarded m prov rows kept tab now req S

theorem memo_eq (m : ReplanAlign.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    memo m prov rows kept tab now req S = ReplanMemo.guarded m prov rows kept tab now req S := by
  cases req with
  | agent cmd inp =>
    cases cmd <;> try rfl
    rename_i ws j
    exact congrArg (fun p => (RepairGate.guardB (.agent (.status ws j) inp) S p, m))
      (plan_eq prov rows kept tab now j ws inp S)
  | other r => rfl

#print axioms plan_eq
#print axioms memo_eq
/-- Preserve the current replan/tree-validation cache and specialize only status.
The complete result, including both memo components, is unchanged. -/
def cached (m : ReplanCache.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanCache.Memo :=
  match req with
  | .agent (.status ws j) inp =>
    let chk := TreeGuardMemo.guard m.trees (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st (plan j ws inp S)
    (chk.1, ⟨m.align, chk.2⟩)
  | _ => ReplanCache.guarded m prov rows kept tab now req S

theorem cached_eq (m : ReplanCache.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    cached m prov rows kept tab now req S = ReplanCache.guarded m prov rows kept tab now req S := by
  cases req with
  | agent cmd inp =>
    cases cmd <;> try rfl
    rename_i ws j
    simp only [cached, ReplanCache.guarded, ReplanDelta.mk, ReplanMemo.mk]
    rw [plan_eq prov rows kept tab now j ws inp S]
  | other r => rfl

#print axioms cached_eq
end Mochi.Remote.LoadedStatus
