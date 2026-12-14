import MochiMread.StringInsertWorld
import MochiMread.StringTailWorld
import MochiMread.StringMappedBuffer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- The caller frame with selected RAM retained while the output buffer changes. -/
structure StringFrame (owned : BitVec 64 → Prop) (caller current : MachineData) : Prop where
  registers : WordFrame {caller with dmem := current.dmem} current
  memory : ∀ address, owned address → current.dmem.get? address=caller.dmem.get? address

theorem StringFrame.refl (owned : BitVec 64 → Prop) (data : MachineData) :
    StringFrame owned data data := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩

/-- Read-only blocks retain all the resources of an already-buffered call. -/
theorem StringFrame.readOnly {owned : BitVec 64 → Prop} {caller before after : MachineData}
    (frame : StringFrame owned caller before) (next : WordFrame before after) :
    StringFrame owned caller after := by
  refine ⟨⟨rfl,next.vectors.trans frame.registers.vectors,next.stack.trans frame.registers.stack,
    next.rbx.trans frame.registers.rbx,next.rbp.trans frame.registers.rbp,
    next.r12.trans frame.registers.r12,next.r13.trans frame.registers.r13,
    next.r14.trans frame.registers.r14,next.r15.trans frame.registers.r15⟩,?_⟩
  intro address member
  rw [next.memory]
  exact frame.memory address member

/-- One actual insertion retains the selected caller RAM and all callee-saved registers. -/
theorem StringFrame.inserted {owned : BitVec 64 → Prop} {caller before : MachineData}
    {base : Int64} {length : UInt64} {byte nextByte : UInt8} {after : MachineState}
    (frame : StringFrame owned caller before)
    (inserted : StringInserted owned before base length byte nextByte after) :
    StringFrame owned caller after.data := by
  obtain ⟨memory,vectors,registers,kept⟩ := inserted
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

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.StringFrame.refl
#print axioms Mochi.Machine.Mread.StringFrame.readOnly
#print axioms Mochi.Machine.Mread.StringFrame.inserted
