import MochiMread.ErrorReadOnly

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Every original byte read by the fixed handler's physical input bundle. -/
def ErrorInitialRead (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (address : BitVec 64) : Prop :=
  ErrorBufferOwned owned base address ∨
    (∃ i : Nat, i<8 ∧ address=(base+2121056).toBitVec+BitVec.ofNat 64 i) ∨
    (∃ offset : Nat, offset ∈ [8,16,24,32] ∧ ∃ i : Nat, i<8 ∧
      address=data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i)

/-- The selected byte relation retains any declared native eight-byte scratch word. -/
theorem error_initial_stack_frame (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (offset : Nat) (member : offset ∈ [8,16,24,32])
    (frame : ∀ p, ErrorInitialRead owned data base p → current.dmem.get? p=data.dmem.get? p) :
    Mem.loadInt current.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=
      Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8 := by
  apply Mem.loadInt_congr
  intro i bounded
  exact frame _ (Or.inr (Or.inr ⟨offset,member,i,bounded,rfl⟩))

end Mochi.Machine.Mread
