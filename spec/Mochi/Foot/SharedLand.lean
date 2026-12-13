import Mochi.Foot.CachedRepair
import Mochi.Impl.Fast.ReplayLinear

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot

def guardStateLinear (S : SnapF) : Except String FState :=
  match S.rd with
  | .error e => .error e
  | .ok _ => FState.loadLinear S.bytes S.l

theorem guardStateLinear_eq (S : SnapF) : guardStateLinear S = guardState S := by
  cases hr : S.rd <;> simp only [guardStateLinear,guardState,hr,FState.loadLinear_eq]

/-- Reuse one compatibility load for planning and repair admission. The state
is local to the bounded planning attempt, never retained by the parent. -/
@[noinline] def planSharedLand (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  if isLand req then
    let state := guardStateLinear S
    let p := daemonPlan prov rows now req ⟨S.bytes,S.l,state⟩
    RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req)
      (Thunk.pure state) p
  else planRepaired prov rows now req S

theorem planKey_land (prov rows now req S) (h : isLand req = true) :
    planKey prov rows now req S =
      daemonPlan prov rows now req ⟨S.bytes,S.l,guardState S⟩ := by
  cases req with
  | other r => cases h
  | agent cmd inp =>
    cases cmd <;> simp only [isLand, Bool.false_eq_true] at h
    cases hr : S.rd <;>
      simp only [planKey,planWsCached,planRd,Foot.planRd,isWs,isLand,
        guardState,hr,reloadPlan,Bool.false_eq_true,ite_true,ite_false]

theorem planSharedLand_eq (prov rows now req S) :
    planSharedLand prov rows now req S = planRepaired prov rows now req S := by
  unfold planSharedLand
  split
  · next h =>
      rw [guardStateLinear_eq]
      unfold planRepaired
      rw [planKey_land prov rows now req S h]
      rw [RepairGate.guardLazy_eq,RepairGate.guardLazy_eq]
      rfl
  · rfl

def opsSharedLand (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : FOps :=
  { opsCachedRepaired prov rows objects log D with plan := planSharedLand prov rows }

theorem opsSharedLand_eq (prov rows objects log D) :
    opsSharedLand prov rows objects log D = opsCachedRepaired prov rows objects log D := by
  unfold opsSharedLand
  simp only [show planSharedLand prov rows = planRepaired prov rows by
    funext now req S; exact planSharedLand_eq prov rows now req S]
  rfl

theorem opsSharedLandPrepared_sound (prov rows) {D : Disk.RdTables} {textIndex : Option Disk.Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    FOk2 (opsSharedLand prov rows objects log (preparedStoreText D textIndex))
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  rw [opsSharedLand_eq]
  exact opsCachedRepairedPrepared_sound prov rows hl I hD hT

#print axioms planKey_land
#print axioms guardStateLinear_eq
#print axioms planSharedLand_eq
#print axioms opsSharedLand_eq
#print axioms opsSharedLandPrepared_sound
end Mochi.Remote.RdMachine
