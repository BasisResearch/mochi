import MochiMread.SpanCells

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap

/-- Both span output words, the full flag return, selected RAM and the System V caller frame. -/
structure SpanReturn (owned : BitVec 64 → Prop) (data : MachineData)
    (offset length : Nat) (flag : UInt64) (state : MachineState) : Prop where
  caller : ByteReturn owned data flag.toUInt8 state
  vectors : state.data.zmms=data.zmms
  value : state.data.regs.rax=flag
  offsetWord : Mem.loadInt state.data.dmem data.regs.rsi.toBitVec 8=some (offset : Int)
  lengthWord : Mem.loadInt state.data.dmem data.regs.rdx.toBitVec 8=some (length : Int)

/-- The native word return lifts through an earlier caller frame and selected memory equality. -/
theorem span_return_of_word (owned : BitVec 64 → Prop) (caller current : MachineData)
    (memory : DataMem) (offset length : Nat) (flag : UInt64) (state : MachineState)
    (frame : WordFrame {caller with dmem := memory} {current with dmem := memory})
    (returned : U8Result {current with dmem := memory} flag state)
    (retained : ∀ address, owned address → state.data.dmem.get? address=caller.dmem.get? address)
    (offsetWord : Mem.loadInt state.data.dmem caller.regs.rsi.toBitVec 8=some (offset : Int))
    (lengthWord : Mem.loadInt state.data.dmem caller.regs.rdx.toBitVec 8=some (length : Int)) :
    SpanReturn owned caller offset length flag state := by
  have lifted := frame.result returned
  rcases lifted with ⟨value,_,vectors,stack,rbx,rbp,r12,r13,r14,r15⟩
  refine ⟨?_,vectors,value,offsetWord,lengthWord⟩
  refine ⟨?_,retained,stack,rbx,rbp,r12,r13,r14,r15⟩
  rw [value]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_return_of_word
