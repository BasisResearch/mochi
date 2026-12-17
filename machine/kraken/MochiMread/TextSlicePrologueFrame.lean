import MochiMread.TextEscapedSliceSlots

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Equal saved registers give identical PUSH stores over a selected caller memory frame. -/
theorem StringFrame.pushed {owned : BitVec 64 → Prop} {before after : MachineData}
    (frame : StringFrame owned before after) (source : Reg64)
    (value : after.regs.get64 source=before.regs.get64 source) :
    StringFrame owned (pushedData before source) (pushedData after source) := by
  refine ⟨⟨rfl,frame.registers.vectors,?_,frame.registers.rbx,frame.registers.rbp,
    frame.registers.r12,frame.registers.r13,frame.registers.r14,frame.registers.r15⟩,?_⟩
  · change after.regs.rsp-8=before.regs.rsp-8
    rw [frame.registers.stack]
  · intro address member
    change (Mem.storeInt after.dmem (after.regs.get64 .rsp-8#64) 8
      (after.regs.get64 source).toInt).get? address=
      (Mem.storeInt before.dmem (before.regs.get64 .rsp-8#64) 8
        (before.regs.get64 source).toInt).get? address
    have stack : after.regs.get64 .rsp=before.regs.get64 .rsp :=
      congrArg UInt64.toBitVec frame.registers.stack
    rw [stack,value]
    exact text_store_memory_frame owned before.dmem after.dmem _ 8 _ frame.memory address member

/-- The four actual slice saves preserve selected heap equality across the restored text caller. -/
theorem StringFrame.slicePrologue {owned : BitVec 64 → Prop} {before after : MachineData}
    (frame : StringFrame owned before after) :
    StringFrame owned (putSlicePrologueData before) (putSlicePrologueData after) := by
  have first := frame.pushed .r13 (congrArg UInt64.toBitVec frame.registers.r13)
  have second := first.pushed .r12 (congrArg UInt64.toBitVec first.registers.r12)
  have third := second.pushed .rbp (congrArg UInt64.toBitVec second.registers.rbp)
  exact third.pushed .rbx (congrArg UInt64.toBitVec third.registers.rbx)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.StringFrame.pushed
#print axioms Mochi.Machine.Mread.StringFrame.slicePrologue
