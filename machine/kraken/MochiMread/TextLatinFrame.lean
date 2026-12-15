import MochiMread.TextLatinSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem TextLatinByteResult.callerFrame {owned : BitVec 64 → Prop} {caller before after : MachineData}
    {base : Int64} {length : UInt64} {pending : ByteArray} {byte : UInt8}
    (result : TextLatinByteResult owned before base length pending byte after)
    (frame : StringFrame owned caller before) : StringFrame owned caller after := by
  rcases result with ⟨memory,vectors,⟨nextRax,nextRdx,registers⟩,represented,countWord,kept⟩
  refine ⟨⟨rfl,vectors.trans frame.registers.vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa only [registers] using frame.registers.stack
  · simpa only [registers] using frame.registers.rbx
  · simpa only [registers] using frame.registers.rbp
  · simpa only [registers] using frame.registers.r12
  · simpa only [registers] using frame.registers.r13
  · simpa only [registers] using frame.registers.r14
  · simpa only [registers] using frame.registers.r15
  · intro address member
    exact (kept address member).trans (frame.memory address member)

theorem TextLatinIterationResult.callerFrame {owned : BitVec 64 → Prop} {caller before after : MachineData}
    {base : Int64} {length : UInt64} {pending : ByteArray} {byte : UInt8}
    (result : TextLatinIterationResult owned before after base length pending byte)
    (frame : StringFrame owned caller before) : StringFrame owned caller after := by
  obtain ⟨nextRax,nextRdx,registers⟩ := result.registers
  refine ⟨⟨rfl,result.vectors.trans frame.registers.vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa only [registers] using frame.registers.stack
  · simpa only [registers] using frame.registers.rbx
  · simpa only [registers] using frame.registers.rbp
  · simpa only [registers] using frame.registers.r12
  · simpa only [registers] using frame.registers.r13
  · simpa only [registers] using frame.registers.r14
  · simpa only [registers] using frame.registers.r15
  · intro address member
    exact (result.kept address member).trans (frame.memory address member)

theorem TextLatinByteResult.sourceRegisters {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {length : UInt64} {pending : ByteArray} {byte : UInt8}
    (result : TextLatinByteResult owned before base length pending byte after) :
    after.regs.r8=before.regs.r8 ∧ after.regs.r9=before.regs.r9 ∧
      after.regs.r10=before.regs.r10 ∧ after.regs.rdi=before.regs.rdi := by
  obtain ⟨nextRax,nextRdx,registers⟩ := result.2.2.1
  simp only [registers,and_self]

theorem TextLatinIterationResult.sourceRegisters {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {length : UInt64} {pending : ByteArray} {byte : UInt8}
    (result : TextLatinIterationResult owned before after base length pending byte) :
    after.regs.r8=before.regs.r8+1 ∧ after.regs.r9=before.regs.r9 ∧
      after.regs.r10=before.regs.r10 ∧ after.regs.rdi=before.regs.rdi := by
  obtain ⟨nextRax,nextRdx,registers⟩ := result.registers
  simp only [registers,and_self]

end Mochi.Machine.Mread
