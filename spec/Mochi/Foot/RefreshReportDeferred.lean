import Mochi.Foot.RefreshConflict
import Mochi.Foot.ReportFlagsThin

set_option autoImplicit false

/-! Expand the old report change only when its conflicted continuation observes it.
The flags projection and complete continuation remain equal for arbitrary reads. -/
namespace Mochi.Foot.RefreshReportDeferred
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

theorem clean_change_irrel (rows : List (ChangeId × List Flag))
    (inp : Mochi.Impl.Agent.Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (R A : Rd) (n h : ChangeId) (c d : Change Mochi.Impl.R) (r : Report)
    (hc : r.conflicts.isEmpty = true) :
    RefreshRd.readResult rows inp files json ws R A n h c r =
      RefreshRd.readResult rows inp files json ws R A n h d r := by
  simp only [RefreshRd.readResult,hc,Bool.not_true,Bool.false_eq_true,ite_false]

theorem report_change (R : Rd) (cid : ChangeId) (c : Change Mochi.Impl.R) (r : Report)
    (h : ReportRd.report R cid = .ok (c,r)) : ReportRd.change R cid = some c := by
  unfold ReportRd.report at h
  split at h
  · cases h
  · cases hc : ReportRd.change R cid with
    | none => simp only [hc] at h; cases h
    | some d =>
      simp only [hc] at h
      cases h
      rfl

def result (rows : List (ChangeId × List Flag)) (inp : Mochi.Impl.Agent.Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (R A : Rd) (n h cid : ChangeId)
    (o : CObj) : List Action :=
  match ReportFlagsThin.report A cid with
  | .error e => failA json e
  | .ok r =>
    let c := if r.conflicts.isEmpty then Thin.expandT o
      else (ReportRd.change A cid).getD (Thin.expandT o)
    RefreshRd.readResult rows inp files json ws R A n h c r

theorem result_eq (rows inp files json ws R A n h cid o) :
    result rows inp files json ws R A n h cid o =
      (match ReportRd.report A cid with
      | .error e => failA json e
      | .ok (c,r) => RefreshRd.readResult rows inp files json ws R A n h c r) := by
  unfold result
  rw [ReportFlagsThin.report_eq]
  cases he : ReportRd.report A cid with
  | error e => rfl
  | ok cr =>
    obtain ⟨c,r⟩ := cr
    dsimp only [Except.map,Prod.snd]
    split
    · next hc => exact clean_change_irrel rows inp files json ws R A n h _ _ r hc
    · rw [report_change A cid c r he]
      rfl

def singleClean (R : Rd) (rows : List (ChangeId × List Flag))
    (inp : Mochi.Impl.Agent.Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (n h : ChangeId) : Option (List Action) :=
  if !R.main.contains n then none else
  if !wfB (mkWorkspaceB files).paths then none else
  let o := snapshotObjRd R (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  some (result rows inp files json ws R A n h o.id o)

theorem singleClean_eq (R rows inp files json ws n h) :
    singleClean R rows inp files json ws n h = RefreshRd.singleClean R rows inp files json ws n h := by
  simp only [singleClean,result_eq,RefreshRd.singleClean]
  rfl

def singleAny (R : Rd) (rows : List (ChangeId × List Flag))
    (inp : Mochi.Impl.Agent.Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (n h : ChangeId) : Option (List Action) :=
  let us := undecidedRd R (some n) []
  let uh := undecidedRd R (some h) []
  if !us.isEmpty || !uh.isEmpty then some (RefreshRd.readConflicted R inp files json ws n h us uh)
  else singleClean R rows inp files json ws n h

theorem singleAny_eq (R rows inp files json ws n h) :
    singleAny R rows inp files json ws n h = RefreshRd.singleAny R rows inp files json ws n h := by
  simp only [singleAny,singleClean_eq,RefreshRd.singleAny]

@[csimp] theorem singleAny_eq_deferred : @RefreshRd.singleAny = @singleAny := by
  funext R rows inp files json ws n h
  exact (singleAny_eq R rows inp files json ws n h).symm

#print axioms report_change
#print axioms clean_change_irrel
#print axioms result_eq
#print axioms singleClean_eq
#print axioms singleAny_eq
#print axioms singleAny_eq_deferred
end Mochi.Foot.RefreshReportDeferred
