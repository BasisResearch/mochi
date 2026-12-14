import MochiMread.ErrorFlatDamaged

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- All original bytes used by the wrappers and their fixed diagnostic resource bundle. -/
def DamagedInitialRead (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (address : BitVec 64) : Prop :=
  owned address ∨
    (∃ i : Nat, i<readerDamagedBytes.length ∧ address=base.toBitVec+BitVec.ofNat 64 i) ∨
    (∃ offset : Nat, offset ∈ [8,16] ∧ ∃ i : Nat, i<8 ∧
      address=data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i) ∨
    ErrorInitialRead owned {data with regs := (damagedDie3Data data base).regs}
      (base+Int64.ofInt (-176)) address

/-- Selected wrapper stack bytes retain their complete original readable word. -/
theorem damaged_initial_stack_frame (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (offset : Nat) (member : offset ∈ [8,16])
    (frame : ∀ p, DamagedInitialRead owned data base p → current.dmem.get? p=data.dmem.get? p) :
    Mem.loadInt current.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=
      Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8 := by
  apply Mem.loadInt_congr
  intro i bounded
  exact frame _ (Or.inr (Or.inr (Or.inl ⟨offset,member,i,bounded,rfl⟩)))

end Mochi.Machine.Mread
