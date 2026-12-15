import MochiMread.TextLatinHeapFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- A framed native entry composes with the complete Latin span while restoring the original text caller. -/
theorem TextLatinCompleteResult.originalCaller {retained owned : BitVec 64 → Prop}
    {data caller : MachineData} {base stop : Int64} {origin : UInt64} {bytes pending : ByteArray}
    {initial : OutputWorld} {final : WorldState ProcessWorld}
    (result : TextLatinCompleteResult owned caller base stop origin bytes initial pending data.regs.rbx data.regs.rbp final)
    (subset : ∀ address, retained address → owned address)
    (frame : StringFrame retained {data with regs := {data.regs with rsp := (textPrologueData data).regs.rsp}} caller) :
    TextPackedLatinResult retained data base stop origin bytes initial pending final := by
  have restored : StringFrame retained
      {data with regs := {data.regs with rsp := data.regs.rsp+8}}
      {caller with regs := {caller.regs with
        rsp := caller.regs.rsp+16+8+8+8,rbx := data.regs.rbx,rbp := data.regs.rbp}} := by
    refine ⟨⟨rfl,frame.registers.vectors,?_,rfl,rfl,frame.registers.r12,
      frame.registers.r13,frame.registers.r14,frame.registers.r15⟩,frame.memory⟩
    have stack : caller.regs.rsp=(textPrologueData data).regs.rsp := frame.registers.stack
    change caller.regs.rsp+16+8+8+8=data.regs.rsp+8
    rw [stack]
    exact text_packed_return_stack data
  have retainedResult := result.restrict subset
  rcases retainedResult with success | failed
  · obtain ⟨position,stderr,remaining,cursor,output⟩ := success
    exact Or.inl ⟨position,stderr,remaining,cursor.rebase restored,output⟩
  · exact Or.inr failed

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextLatinCompleteResult.originalCaller
