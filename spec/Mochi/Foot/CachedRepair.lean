import Mochi.Foot.CachedText
import Mochi.Foot.RepairGuarded

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Disk

/-- Preserve the current dirty-tree repair guard and prepare post-commit reads. -/
def opsCachedRepaired (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : RdMachine.FOps :=
  {RdMachine.opsRepaired prov rows objects log D with
    after := fun R b => afterKeyReads R b.objs b.recs}

theorem opsCachedRepaired_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) :
    RdMachine.FOk2 (opsCachedRepaired prov rows objects log D)
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  have H := RdMachine.opsRepaired_sound prov rows hl hD
  refine ⟨H.boot,?_,H.plan⟩
  intro R st ob lb b hl I hR
  change StoreReadsFor (afterKeyReads R b.objs b.recs) (st.extend b.objs b.recs)
  rw [afterKeyReads_eq I hR]
  exact StoreRd.after_sound hl I hR b.objs b.recs

theorem opsCachedRepairedPrepared_sound (prov rows) {D : RdTables} {textIndex : Option Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    RdMachine.FOk2 (opsCachedRepaired prov rows objects log (preparedStoreText D textIndex))
      (fun now req T => RepairGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  rw [preparedStoreText_eq,preparedStoreCached_eq]
  exact opsCachedRepaired_sound prov rows hl (preparedStore_agrees hl I hD hT)

#print axioms opsCachedRepaired_sound
#print axioms opsCachedRepairedPrepared_sound
end Mochi.Foot
