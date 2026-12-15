import Mochi.Hot.Gate

/-! The project launcher may select the existing hot planner for an imported
Twin store. This changes no admission rule: its runtime checkers still select
history on failure. The same provenance and collision premises as C27-G give
complete plan equality, including bytes and all server/client actions. -/
namespace Mochi.Remote.VerifiedProject
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

 theorem gated_eq_history (hF : NoCollisionF) (hR : NoCollisionR)
    {S : Snap} (h : SnapOK S) {rd : Disk} (ht : Twin ⟨S.o,S.l⟩ rd)
    (now : Nat) (req : Req) :
    planOnG true now req S = planOnG false now req S := by
  rw [planOnG_eq hF hR true h (fun _ => ⟨rd,ht⟩),
      planOnG_eq hF hR false h (fun hf => by cases hf)]

 theorem report_eq_history {d rd : Disk} (ht : Twin d rd) {st : FState}
    (hl : FState.load d.objs d.log = .ok st) (cid : ChangeId) :
    Mochi.Impl.Agent.reportDataOnF st cid = Mochi.Impl.Agent.reportDataOn st cid :=
  Mochi.Impl.Agent.reportDataOnF_eq_On ht hl cid

#print axioms gated_eq_history
#print axioms report_eq_history
end Mochi.Remote.VerifiedProject
