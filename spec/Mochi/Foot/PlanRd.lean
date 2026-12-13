import Mochi.Foot.Wire
import Mochi.Foot.Refresh
import Mochi.Impl.Agent.ResolveReads

/-! Concrete request routing over reads. Byte-store compatibility paths are
explicit; no footprint inventory is enumerated by the runtime planner. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- The first integrated router. Land retains the existing capped fallback
until the independently owned P4 planner is available. -/
def planRd (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (o l : ByteArray) : Plan :=
  let S : SnapB := ⟨o, l, .ok default⟩
  if isLand req then reloadPlan prov rows now req S
  else if isRefreshResolve req then planRRF replyF prov rows now R req S
  else if isWs req then planWsF prov rows now R req S
  else if isAgentRead req then planReadF prov rows now R req S
  else planOtherF prov rows now R req S

/-- The streamed planners observe only the snapshot's bytes, never its
placeholder state. This erases the logical footprint witness at runtime. -/
theorem planReadF_state (prov rows now R req o l) (F G : FState) :
    planReadF prov rows now R req ⟨o,l,.ok F⟩ =
      planReadF prov rows now R req ⟨o,l,.ok G⟩ := by
  rfl

theorem planWsF_state (prov rows now R req o l) (F G : FState) :
    planWsF prov rows now R req ⟨o,l,.ok F⟩ =
      planWsF prov rows now R req ⟨o,l,.ok G⟩ := by
  rfl

theorem planOtherF_state (prov rows now R req o l) (F G : FState) :
    planOtherF prov rows now R req ⟨o,l,.ok F⟩ =
      planOtherF prov rows now R req ⟨o,l,.ok G⟩ := by
  rfl

/-- Exact batch, server messages and reply equality to the existing planner.
The full state occurs solely in this proof's premises. -/
theorem planRd_eq {R : Rd} {st : FState} {o l : ByteArray}
    (hl : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov rows now req) :
    planRd prov rows now R req o l = daemonPlan prov rows now req ⟨o,l,.ok st⟩ := by
  unfold planRd
  dsimp only
  by_cases h1 : isLand req = true
  · rw [if_pos h1]; exact reloadPlan_eq hl prov rows now req default
  rw [if_neg h1]
  by_cases h2 : isRefreshResolve req = true
  · rw [if_pos h2]; exact planRRF_eq replyF hl I hR prov rows now req default
  rw [if_neg h2]
  by_cases h3 : isWs req = true
  · rw [if_pos h3, planWsF_state prov rows now R req o l default st]
    exact ws_part prov rows now R st st o l req h3 hl I hR (PreviewRd.self_foot I _)
  rw [if_neg h3]
  by_cases h4 : isAgentRead req = true
  · rw [if_pos h4, planReadF_state prov rows now R req o l default st]
    exact reads_part prov rows now R st st o l req h4 hl I hR (PreviewRd.self_foot I _)
  rw [if_neg h4, planOtherF_state prov rows now R req o l default st]
  simp only [Bool.not_eq_true] at h1 h2 h3 h4
  exact other_part prov rows now R st st o l req (isOther_of h1 h2 h3 h4) hl I hR
    (PreviewRd.self_foot I _)

/-- The compatibility land part has exactly the original contract. -/
def planLandReload (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (_R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  reloadPlan prov rows now req S

theorem land_reload_part : PartSound2 isLand (fun _ _ => {}) planLandReload := by
  intro prov rows now R st F o l req _ hl _ _ _
  exact reloadPlan_eq hl prov rows now req F

/-- Every currently available part, assembled under the unchanged interface.
The bare builder is a logical witness only: planRd erases it before execution. -/
def integratedParts : Parts2 where
  build := buildBare
  build_ok := buildBare_sound
  land := ⟨fun _ _ => {}, planLandReload, land_reload_part⟩
  rr := ⟨needRR needReply, planRRF replyF, refresh_part_direct needReply replyF⟩
  ws := ⟨needWs, planWsF, ws_part⟩
  reads := ⟨needRead, planReadF, reads_part⟩
  other := ⟨needOther, planOtherF, other_part⟩

/-- Unconditional equality to the existing Parts2 routing. -/
theorem integratedParts_planR (prov rows now R req o l) :
    integratedParts.planR prov rows now R req o l = planRd prov rows now R req o l := by
  rfl

/-- Snapshot planning retains only the read interface and mapped bytes. -/
def planSnapRd (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd with
  | .ok R => planRd prov rows now R req S.bytes S.l
  | .error e => daemonPlan prov rows now req ⟨S.bytes,S.l,.error e⟩

theorem planSnapRd_eq (prov rows now req S) :
    planSnapRd prov rows now req S = integratedParts.plan prov rows now req S := by
  cases S.rd <;> rfl

/-- Reuses the already proved machine's planning simulation. -/
theorem planSnapRd_sound (prov rows now req S S') (h : RelF2 S S') (I : InvSnap S') :
    planSnapRd prov rows now req S = mkOfGT prov rows none none now req S' := by
  rw [planSnapRd_eq]
  exact integratedParts.plan_ok prov rows now req S S' h I

#print axioms planRd_eq
#print axioms integratedParts_planR
#print axioms planSnapRd_sound

/-- Resolve still rereads every key of each named stale landing. The tree is
flattened once, just as the existing flagReadsF implementation does. -/
def flagReadsRd (R : Rd) (ids : List String) : List (List String) :=
  let ops := (R.head treePath).treeOps.toList
  let fo := filesT ops
  ids.flatMap fun id => match landingOfId id with
    | some c => ((R.obj c).map (·.reads) |>.getD []).filterMap (keyPathT ops fo)
    | none => []

theorem flagReadsRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (ids : List String) :
    flagReadsRd R ids = flagReadsF st ids := by
  unfold flagReadsRd flagReadsF
  simp only [hR.head]
  congr 1
  funext id
  cases landingOfId id <;> simp only [readsOf, hR.obj]

def withFlagReadsRd (R : Rd) (inp : Input) : ACmd → ACmd
  | .resolve ids ws it rd j =>
    let has := rd ++ parseReads inp.reads
    .resolve ids ws it (rd ++ ((flagReadsRd R ids).eraseDups.filter fun p => !has.contains p)) j
  | c => c

theorem withFlagReadsRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (inp : Input) :
    withFlagReadsRd R inp = ACmd.withFlagReads st inp := by
  funext cmd
  cases cmd <;> simp only [withFlagReadsRd, ACmd.withFlagReads, flagReadsRd_eq hR]

#print axioms flagReadsRd_eq
#print axioms withFlagReadsRd_eq

end Mochi.Foot
