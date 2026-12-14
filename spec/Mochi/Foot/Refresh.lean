import Mochi.Foot.ReloadHash
import Mochi.Foot.RefreshEarly
import Mochi.Foot.RefreshFast
import Mochi.Foot.RefreshAll
import Mochi.Foot.ResolveFast
import Mochi.Foot.SnapshotPlan
import Mochi.Foot.RefreshBytes
import Mochi.Foot.RefreshPaths
import Mochi.Foot.RetryRead

/-! Refresh/resolve read consumers and an exact planner with explicit byte-store compatibility branches. Full streaming continuation work remains active. -/

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- The streamed continuations retain no FState operation footprint.
The compatibility paths plan from the snapshot's bytes. -/
def needRR (_needR : Rd → ChangeId → Need) (_R : Rd) (_req : ReqB) : Need := {}

/-- The currently streamed request continuations. -/
def rrActions (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) : Option (List Action) :=
  match rows, req with
  | some rs, .agent (.refresh ws j) inp =>
    if prov && readGate R then RefreshRd.tryRefresh R rs now ws j inp else none
  | some rs, .agent (.resolve ids ws it rd j) inp =>
    if prov && readGate R then ResolveRd.tryResolve R rs now ids ws it rd j inp else none
  | _, _ => none

theorem rrActions_sound {R : Rd} {st : FState} {o l : ByteArray}
    (hl : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (acts : List Action) (hr : rrActions prov rows now R req = some acts) :
    daemonPlan prov rows now req ⟨o,l,.ok st⟩ = actionsPlan acts := by
  cases rows with
  | none => cases hr
  | some rs =>
    cases req with
    | other r => cases hr
    | agent cmd inp =>
      cases cmd <;> try cases hr
      case refresh ws j =>
        simp only [rrActions] at hr
        split at hr
        · next hg => exact RefreshRd.tryRefresh_sound hl I hR prov rs now ws j inp acts hg hr
        · cases hr
      case resolve ids ws it rd j =>
        simp only [rrActions] at hr
        split at hr
        · next hg => exact ResolveRd.tryResolve_sound hl I hR prov rs now ids ws it rd j inp acts hg hr
        · cases hr

/-- Refresh routes whose replies include conflict-side files after batching. -/
def rrPlan (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) : Option Plan :=
  match rows, req with
  | some rs, .agent (.refresh ws j) inp =>
    if prov && readGate R then RefreshRd.tryPlan R rs now ws j inp else none
  | _, _ => none

theorem rrPlan_sound {R : Rd} {st : FState} {o l : ByteArray}
    (hl : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (p : Plan) (hr : rrPlan prov rows now R req = some p) :
    daemonPlan prov rows now req ⟨o,l,.ok st⟩ = p := by
  cases rows with
  | none => cases hr
  | some rs =>
    cases req with
    | other r => cases hr
    | agent cmd inp =>
      cases cmd <;> try cases hr
      case refresh ws j =>
        simp only [rrPlan] at hr
        split at hr
        · next hg => exact RefreshRd.tryPlan_sound hl I hR prov rs now ws j inp p hg hr
        · cases hr

/-- Metadata failures, refreshes including multihead/conflicted routes, and accepted fresh
resolves run from reads. Deferred guards select the explicit byte-store compatibility path. -/
def planRRF (_reply : PreviewRd.ReplyFn) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent cmd inp =>
    match RefreshRd.early R cmd inp.base.toList with
    | some acts => actionsPlan acts
    | none =>
      match rrPlan prov rows now R req with
      | some p => p
      | none =>
        match rrActions prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlan prov rows now req S
  | _ => reloadPlan prov rows now req S

/-- Sound independently of the old, uninhabited reply contract. The explicit
fallback is part of this implementation, not a memory-bound claim. -/
theorem planRRF_eq (reply : PreviewRd.ReplyFn) {R : Rd} {st : FState}
    {o l : ByteArray} (hl : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (F : FState) :
    planRRF reply prov rows now R req ⟨o,l,.ok F⟩ = daemonPlan prov rows now req ⟨o,l,.ok st⟩ := by
  cases req with
  | other r => exact reloadPlan_eq hl prov rows now _ F
  | agent cmd inp =>
    cases he : RefreshRd.early R cmd inp.base.toList with
    | none =>
      cases hp : rrPlan prov rows now R (.agent cmd inp) with
      | none =>
        cases ha : rrActions prov rows now R (.agent cmd inp) with
        | none => simpa only [planRRF, he, hp, ha] using reloadPlan_eq hl prov rows now (.agent cmd inp) F
        | some acts =>
          simp only [planRRF, he, hp, ha]
          exact (rrActions_sound hl I hR prov rows now (.agent cmd inp) acts ha).symm
      | some p =>
        simp only [planRRF, he, hp]
        exact (rrPlan_sound hl I hR prov rows now (.agent cmd inp) p hp).symm
    | some acts =>
      simp only [planRRF, he]
      exact (RefreshRd.prefix_sound hR I prov rows now cmd inp o l acts he).symm

/-- A directly usable PartSound2 witness with no reply-contract premise.
The concrete P5 read reply and each constructed callback are proved locally. -/
theorem refresh_part_direct (needR : Rd → ChangeId → Need) (replyF : PreviewRd.ReplyFn) :
    PartSound2 isRefreshResolve (needRR needR) (planRRF replyF) := by
  intro prov rows now R st F o l req _hon hl I hR _hF
  exact planRRF_eq replyF hl I hR prov rows now req F

theorem refresh_part (needR : Rd → ChangeId → Need) (replyF : PreviewRd.ReplyFn)
    (_H : ReplySound2 needR replyF) :
    PartSound2 isRefreshResolve (needRR needR) (planRRF replyF) := by
  intro prov rows now R st F o l req _hon hl I hR _hF
  exact planRRF_eq replyF hl I hR prov rows now req F

end Mochi.Foot
