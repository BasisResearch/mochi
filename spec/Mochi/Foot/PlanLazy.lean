import Mochi.Foot.Daemon
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planWsLazy (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapF) : Plan :=
  match req with
  | .agent (.wsRm n j) inp => actionsPlan (runAOnRest (.wsRm n j)
      { inp.toInput with now := now } (Thunk.pure []) (Thunk.pure []) default)
  | .agent (.wsView n j) inp =>
      -- Same per-key synthetic merge as `planWsF`; bytes stay unforced.
      match readFrontier R with
      | [f] => actionsPlan (
          if !validWsName n then failA j s!"invalid workspace name {n}" else
          if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
          checkoutVMark now j n (readSides R) (readView R f) (wsDir n) (viewMarker [f]))
      | _ =>
          if R.hasObj (MergedReader.hash R (readFrontier R) n) then
            reloadPlan prov rows now req ⟨S.bytes,S.l,.ok default⟩
          else actionsPlan (
            if !validWsName n then failA j s!"invalid workspace name {n}" else
            if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
            readMergedCheckout now j n R)
  | .agent (.wsNew n (some i) j) inp => actionsPlan (
      if !validWsName n then failA j s!"invalid workspace name {n}" else
      if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
      if readMainHas R i then checkoutV now j n (readSides R) (readView R i) (wsDir n) (.change i)
      else failA j s!"change {i} has not landed")
  | .agent (.wsNew n none j) inp =>
      match readFrontier R with
      | [f] => actionsPlan (
          if !validWsName n then failA j s!"invalid workspace name {n}" else
          if !inp.toInput.files.isEmpty || !inp.toInput.base.isEmpty then failA j s!"workspace {n} already exists" else
          checkoutV now j n (readSides R) (readView R f) (wsDir n) (.change f))
      | _ => reloadPlan prov rows now req ⟨S.bytes,S.l,.ok default⟩
  | _ => reloadPlan prov rows now req ⟨S.bytes,S.l,.ok default⟩


theorem planWsLazy_eq (prov rows now R req S) :
    planWsLazy prov rows now R req S =
      planWsF prov rows now R req ⟨S.bytes,S.l,.ok default⟩ := by rfl

/-- Force the objects only on a compatibility path. -/
def planRdLazy (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd with
  | .ok D =>
    if isWs req then planWsLazy prov rows now D.reads req S
    else Foot.planRd prov rows now D.reads req S.bytes S.l
  | .error e => daemonPlan prov rows now req ⟨S.bytes,S.l,.error e⟩

@[csimp] theorem planRd_eq_lazy : @planRd = @planRdLazy := by
  funext prov rows now req S
  cases hs : S.rd with
  | error e => simp only [planRd,planRdLazy,hs]
  | ok D =>
    cases req with
    | other r => rfl
    | agent cmd inp =>
      cases cmd <;> simp only [planRd,planRdLazy,hs,isWs,isLand,isRefreshResolve,
        isAgentRead,Foot.planRd,planWsLazy_eq,Bool.false_eq_true,ite_false,ite_true]

#print axioms planRd_eq_lazy
end Mochi.Remote.RdMachine
