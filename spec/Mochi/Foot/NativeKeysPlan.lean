import Mochi.Foot.NativePlan
import Mochi.Foot.LandKeys
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot
def planNativeKeys (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match NativeLand.tryLandKeys cache D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else planIndexed prov rows now req S
      | none => planIndexed prov rows now req S
    else planIndexed prov rows now req S
  | _,_ => planIndexed prov rows now req S

theorem planNativeKeys_eq (cache prov rows now req S)
    (h : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planNativeKeys cache prov rows now req S = planNative prov rows now req S := by
  cases hr : S.rd with
  | error e => simp only [planNativeKeys,planNative,hr]
  | ok D =>
    cases req with
    | other r => simp only [planNativeKeys,planNative,hr]
    | agent cmd inp =>
      cases cmd <;> simp only [planNativeKeys,planNative,hr,cachedGate_eq cache D.reads (h D hr),NativeLand.tryLandKeys_eq cache D.reads (h D hr)] <;> rfl

theorem planNativeKeys_sound (cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planNativeKeys cache prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  rw [planNativeKeys_eq _ _ _ _ _ _ hc]
  exact planNative_sound prov rows now req S T h I
#print axioms planNativeKeys_sound
end Mochi.Remote.RdMachine
