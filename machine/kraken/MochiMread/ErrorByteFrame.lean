import MochiMread.ErrorCallFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Read-only argument preparation retains every original physical byte-CALL input. -/
theorem ErrorByteInputs.readOnly (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (payload : ByteArray) (inputs : ErrorByteInputs owned data base payload)
    (memory : current.dmem=data.dmem) (stack : current.regs.rsp=data.regs.rsp) :
    ErrorByteInputs owned current base payload := by
  refine ⟨?_,?_,?_,inputs.short,inputs.helperOwned,?_,?_,?_,?_,
    inputs.countDisjoint,inputs.byteDisjoint,?_,?_,inputs.returnNonnegative,inputs.outside⟩
  · simpa only [memory] using inputs.code
  · simpa only [memory] using inputs.helper
  · simpa only [memory] using inputs.payloadRead
  · simpa only [memory] using inputs.countWord
  · simpa only [memory] using inputs.byteSlot
  · simpa only [memory,stack] using inputs.slot
  · simpa only [stack] using inputs.callSeparate
  · simpa only [stack] using inputs.countStackDisjoint
  · simpa only [stack] using inputs.bufferStackDisjoint

/-- The fixed suffix preserves its caller resources and produces the exact newline-extended buffer. -/
def ErrorSuffixResult (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (payload : ByteArray) (world : ProcessWorld) (final : WorldState ProcessWorld) : Prop :=
  final.cpu.pc=base+64 ∧ final.world=world ∧ StringFrame owned data final.cpu.data ∧
    Mem.loadInt final.cpu.data.dmem (base+2121056).toBitVec 8=some ((payload.size+1 : Nat) : Int) ∧
    BytesAt final.cpu.data.dmem (base+2121088).toBitVec (payload.push 10).toList

end Mochi.Machine.Mread
