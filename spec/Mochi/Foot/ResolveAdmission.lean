import Mochi.Foot.ResolveSnapshots
import Mochi.Foot.ResolveRoots

/-! Keep resolve's already prepared reader through its post-plan tree guard.
The original planner and guard remain the reference, including fallback. -/
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

@[noinline] def planResolveSharedAdmission (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd, req with
  | .ok D, .agent (.resolve ..) inp =>
    let E := resolveSharedRootStore cache inp D
    let p := planRRFCached cache replyF prov rows now E.reads req
      ⟨S.bytes,S.l,.ok default⟩
    if admitRd E (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
    else planResolveIndexed tab cache prov rows now req S
  | _, _ => planResolveIndexed tab cache prov rows now req S

theorem planResolveSharedAdmission_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planResolveSharedAdmission tab cache prov rows now req S =
      planResolveSnapshots tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planResolveSharedAdmission,planResolveSnapshots,hr]
  | ok D =>
    cases req with
    | other r => simp only [planResolveSharedAdmission,planResolveSnapshots,hr]
    | agent cmd inp =>
      cases cmd <;> try simp only [planResolveSharedAdmission,planResolveSnapshots,hr]
      case resolve ids ws it rd j =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          simp only [planResolveSharedAdmission,planResolveSnapshots,hr,
            resolveReadStore_eq (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr),
            resolveSharedRootStore_eq (h.2.2.2.2 st hs) (I st hs) hd cache (hc D hr)]

theorem planResolveSharedAdmission_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planResolveSharedAdmission tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [planResolveSharedAdmission_eq tab cache prov rows now req S T h I hc]
  exact planResolveSnapshots_sound tab cache prov rows now req S T h I hc ht

#print axioms planResolveSharedAdmission_eq
#print axioms planResolveSharedAdmission_sound
end Mochi.Remote.RdMachine
