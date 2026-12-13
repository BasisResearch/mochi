import Mochi.Foot.Guarded
import Mochi.Remote.RepairGate

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot

/-- The mapped daemon validates writes only inside its bounded planning child. -/
def planRepaired (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req)
    (Thunk.mk fun _ => guardState S) (planKey prov rows now req S)

theorem planRepaired_sound (prov rows now req S T) (h : RelF2 S T) (I : InvSnap T) :
    planRepaired prov rows now req S =
      RepairGate.guardB req T (mkOfGT prov rows none none now req T) := by
  unfold planRepaired
  rw [RepairGate.guardLazy_eq, planKey_sound prov rows now req S T h I]
  change RepairGate.guard _ _ (guardState S) _ = _
  rw [guardState_eq S T h]
  rfl

def opsRepaired (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : FOps :=
  { opsKey prov rows objects log D with plan := planRepaired prov rows }

theorem opsRepaired_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) :
    FOk2 (opsRepaired prov rows objects log D)
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  exact ⟨StoreRd.bootPinned_sound hl hD,
    fun R st ob lb b hl I hR => StoreRd.after_sound hl I hR b.objs b.recs,
    planRepaired_sound prov rows⟩

theorem opsPreparedRepaired_sound (prov rows) {D : Disk.RdTables} {textIndex : Option Disk.Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    FOk2 (opsRepaired prov rows objects log (preparedStore D textIndex))
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) :=
  opsRepaired_sound prov rows hl (preparedStore_agrees hl I hD hT)

#print axioms planRepaired_sound
#print axioms opsRepaired_sound
#print axioms opsPreparedRepaired_sound
end Mochi.Remote.RdMachine
