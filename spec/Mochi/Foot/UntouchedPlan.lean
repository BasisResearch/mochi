import Mochi.Foot.UntouchedNative
import Mochi.Foot.LandReportThin

/-! The production table planner for the already accepted U landing route.
All old planners and their statements remain available unchanged. -/
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- The same bounded compatibility state, with the accepted U planner on
land requests. It is used only when a native certificate declines the request. -/
def compatibilityPlanU (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  let state := guardStateHash S
  let p := mkOfGTU prov rows none none now req ⟨S.o,S.ot,S.l,state⟩
  RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req) (Thunk.pure state) p

theorem compatibilityPlanU_sound (prov rows now req S T) (h : RelF2 S T) :
    compatibilityPlanU prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  have hs : guardStateHash S = T.st := by
    rw [guardStateHash_eq,guardStateLinear_eq,guardState_eq S T h]
  have he : (⟨S.o,S.ot,S.l,T.st⟩ : SnapT) = T := by
    cases S
    cases T
    rcases h with ⟨rfl,rfl,rfl,_⟩
    rfl
  unfold compatibilityPlanU
  rw [RepairGate.guardLazy_eq,hs,he]
  rfl

def planNativeTableU (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match UntouchedRd.tryLand tab cache D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else compatibilityPlanU prov rows now req S
      | none => compatibilityPlanU prov rows now req S
    else compatibilityPlanU prov rows now req S
  | _,_ => compatibilityPlanU prov rows now req S

theorem planNativeTableU_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planNativeTableU tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  unfold planNativeTableU
  cases hr : S.rd with
  | error e => exact compatibilityPlanU_sound prov rows now req S T h
  | ok D =>
    cases req with
    | other r => exact compatibilityPlanU_sound prov rows now _ S T h
    | agent cmd inp =>
      cases cmd <;> try exact compatibilityPlanU_sound prov rows now _ S T h
      rename_i ws ag it rd j
      dsimp only
      split
      · next hg =>
        cases ha : UntouchedRd.tryLand tab cache D.reads now ws ag it rd j inp with
        | none => simp only [ha]; exact compatibilityPlanU_sound prov rows now _ S T h
        | some acts =>
          simp only [ha]
          split
          · next hadmit =>
            obtain ⟨ho,hot,hlog,hreads,hload⟩ := h
            cases hs : T.st with
            | error e => rw [hr,hs] at hreads; exact hreads.elim
            | ok st =>
              rw [hr,hs] at hreads
              have hg' : (prov && readGate D.reads) = true := by
                simpa only [cachedGate_eq cache D.reads (hc D hr)] using hg
              have hp := UntouchedRd.tryLand_sound T (hload st hs) hs (I st hs) hreads.reads
                tab (ht st hs) cache (hc D hr) prov rows now ws ag it rd j inp acts hg' ha
              rw [hp]
              change actionsPlan acts = RepairGate.guard _ _ T.st (actionsPlan acts)
              rw [hs,admitRd_sound (hload st hs) (I st hs) hreads _ _ _ hadmit]
          · exact compatibilityPlanU_sound prov rows now _ S T h
      · exact compatibilityPlanU_sound prov rows now _ S T h

/-- Preserve framed refresh and every other request. Land uses the table
where the patch is empty and its own canonical side reads otherwise. -/
def planTableLandU (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match req with
  | .agent (.land ..) _ =>
    planNativeTableU tab cache prov rows now req {S with rd := S.rd.map requestStore}
  | _ => planRefreshFramed cache prov rows now req S

theorem mkOfGTU_nonland (prov rows now req T) (hn : isLand req = false) :
    mkOfGTU prov rows none none now req T = mkOfGT prov rows none none now req T := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case land ws ag it rd j => cases hn

theorem planTableLandU_nonland (tab cache prov rows now req S) (hn : isLand req = false) :
    planTableLandU tab cache prov rows now req S = planRefreshFramed cache prov rows now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case land ws ag it rd j => cases hn

theorem planTableLandU_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planTableLandU tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  have he := memoSnapshotFor_eq S T h I
  by_cases hl : isLand req = true
  · cases req with
    | other r => cases hl
    | agent cmd inp =>
      cases cmd <;> try (solve | cases hl)
      case land ws ag it rd j =>
        simpa only [planTableLandU,he] using
          planNativeTableU_sound tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I hc ht
  · have hn : isLand req = false := Bool.eq_false_iff.2 hl
    rw [planTableLandU_nonland tab cache prov rows now req S hn,mkOfGTU_nonland prov rows now req T hn]
    exact planRefreshFramed_sound cache prov rows now req S T h I hc

#print axioms compatibilityPlanU_sound
#print axioms planNativeTableU_sound
#print axioms planTableLandU_sound
end Mochi.Remote.RdMachine
