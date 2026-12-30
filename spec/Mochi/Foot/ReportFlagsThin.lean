import Mochi.Foot.ReportRead
import Mochi.Foot.ResolveThin

/-! A flags-only report does not observe operation pasts. This projection is
also used after a child plan; it must not rebuild the discarded full pasts. -/
namespace Mochi.Foot.ReportFlagsThin
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

theorem change_thin (R : Rd) (cid : ChangeId) :
    (ReportRd.change R cid).map Thin.thin = (R.obj cid).map Thin.expandT := by
  simp only [ReportRd.change,Option.map_map]
  congr 1
  funext o
  simp only [Function.comp_def,Thin.thin,Thin.expandT,ReportRd.expand,Thin.expandEditsF_thin]

theorem stale_thin (R : Rd) (c : Change Mochi.Impl.R) :
    ReportRd.stale R (Thin.thin c) = ReportRd.stale R c := by
  simp only [ReportRd.stale,thin_deps,thin_id,Agent.ResolveThin.thin_twice]
  rfl

def withIndex (stale : Rd → Change Mochi.Impl.R → List (ChangeId × List Path))
    (R : Rd) (cid : ChangeId) : Except String Report :=
  if R.main.toList.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match (R.obj cid).map Thin.expandT with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := stale R c
    let cf := (keys c).filter fun p => !ReportRd.clean R p
    .ok ⟨flagList (!sb.isEmpty) (!cf.isEmpty),sb,cf⟩

def report := withIndex ReportRd.stale

theorem report_eq (R : Rd) (cid : ChangeId) :
    report R cid = (ReportRd.report R cid).map Prod.snd := by
  unfold report withIndex ReportRd.report
  rw [←change_thin]
  split
  · rfl
  · cases hc : ReportRd.change R cid with
    | none => rfl
    | some c =>
      simp only [Option.map_some,stale_thin,Agent.ResolveThin.keys_thin_c]
      rfl

end Mochi.Foot.ReportFlagsThin
