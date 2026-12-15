import MochiMread.PutSliceStack

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Readable eight-byte stack words immediately below the current native stack pointer. -/
def PutSliceStackWords (data : MachineData) (count : Nat) : Prop :=
  ∀ index : Nat, index<count → ∃ old,
    Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 (8*(index+1))) 8=some old

/-- A real PUSH consumes the first declared word and retains all remaining words. -/
theorem put_slice_push_stack_words (data : MachineData) (source : Reg64) (count : Nat)
    (bounded : count≤7) (slots : PutSliceStackWords data (count+1)) :
    PutSliceStackWords (pushedData data source) count := by
  intro index inside
  obtain ⟨old,readable⟩ := slots (index+1) (by omega)
  refine ⟨old,?_⟩
  rw [put_slice_push_lower_relative data source (8*(index+1)) (by omega) (by omega)]
  have offset : 8*(index+1)+8=8*(index+1+1) := by omega
  simpa only [offset] using readable

/-- The four actual saves leave the original fifth word available for the diagnostic CALL. -/
theorem put_slice_prologue_stack_words (data : MachineData) (slots : PutSliceStackWords data 5) :
    PutSliceStackWords (putSlicePrologueData data) 1 := by
  have first := put_slice_push_stack_words data .r13 4 (by decide) slots
  have second := put_slice_push_stack_words (pushedData data .r13) .r12 3 (by decide) first
  have third := put_slice_push_stack_words (pushedData (pushedData data .r13) .r12) .rbp 2 (by decide) second
  exact put_slice_push_stack_words _ .rbx 1 (by decide) third

end Mochi.Machine.Mread
