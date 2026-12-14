import Mochi.Foot.ResolveItems

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planResolveAdmitted (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.resolve ..) inp =>
    let p := ResolveItems.planRRQuick cache replyF prov rows now (resolveSnapshot cache D inp).reads req
      ⟨S.bytes,S.l,.ok default⟩
    if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
    else planResolveIndexed tab cache prov rows now req S
  | _,_ => planResolveIndexed tab cache prov rows now req S

theorem planResolveAdmitted_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) :
    planResolveAdmitted tab cache prov rows now req S = planResolveIndexed tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planResolveAdmitted,hr]
  | ok D =>
    cases req with
    | other r => simp only [planResolveAdmitted,hr]
    | agent cmd inp =>
      cases cmd <;> try simp only [planResolveAdmitted,hr]
      case resolve ids ws it rd j =>
        split
        · next ha =>
          have hd := h.2.2.2.1
          cases hs : T.st with
          | error e => rw [hr,hs] at hd; exact hd.elim
          | ok st =>
            rw [hr,hs] at hd
            have hb : S.bytes = T.bytes := by simp only [SnapF.bytes,SnapT.bytes,h.1,h.2.1]
            have hl : FState.loadB S.bytes S.l = .ok st := by rw [hb,h.2.2.1]; exact h.2.2.2.2 st hs
            simp only [planResolveIndexed,hr]
            rw [RepairGate.guardLazy_eq,guardStateHash_eq,guardStateLinear_eq,guardState_eq S T h,hs]
            exact (admitRd_sound hl (I st hs) hd _ _ _ ha).symm
        · rfl

theorem planResolveAdmitted_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planResolveAdmitted tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [planResolveAdmitted_eq tab cache prov rows now req S T h I]
  exact planResolveIndexed_sound tab cache prov rows now req S T h I hc ht

#print axioms planResolveAdmitted_eq
#print axioms planResolveAdmitted_sound
end Mochi.Remote.RdMachine
