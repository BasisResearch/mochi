import MochiMread.TextSliceInputTransport
import MochiMread.TextPackedRawDerived

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The native text prefix supplies the original slice arguments after restoring its saves. -/
def textPackedRawData (data : MachineData) (size payload : UInt64) : MachineData :=
  {data with
    dmem := (textPackedData (textPrologueData data)).dmem
    regs := {data.regs with
      rdi := payload,
      rsi := size,
      rdx := (textPackedWordsData data).regs.rdx,
      rcx := (textPackedWordsData data).regs.r9,
      r9 := (textPackedWordsData data).regs.r9}}

theorem text_slice_prologue_memory {before after : MachineData}
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    (putSlicePrologueData after).dmem=(putSlicePrologueData before).dmem := by
  simp only [putSlicePrologueData,pushedData,Reg64s.get64,Reg64s.set64,memory,registers]

/-- A selected caller frame composes with the native byte-valued return convention. -/
theorem byte_return_original_caller {retained : BitVec 64 → Prop} {before after : MachineData}
    {value : UInt8} {final : MachineState} (frame : StringFrame retained before after)
    (returned : ByteReturn retained after value final) : ByteReturn retained before value final := by
  refine ⟨returned.value,?_,?_,returned.rbx.trans frame.registers.rbx,
    returned.rbp.trans frame.registers.rbp,returned.r12.trans frame.registers.r12,
    returned.r13.trans frame.registers.r13,returned.r14.trans frame.registers.r14,
    returned.r15.trans frame.registers.r15⟩
  · intro address member
    exact (returned.memory address member).trans (frame.memory address member)
  · simpa only [frame.registers.stack] using returned.stack

theorem BufferedSliceReturn.originalCaller {retained : BitVec 64 → Prop}
    {before after : MachineData} {base : Int64} {pending : ByteArray} {touched : Nat}
    {final : MachineState} (frame : StringFrame retained before after)
    (returned : BufferedSliceReturn retained after base pending touched final) :
    BufferedSliceReturn retained before base pending touched final := by
  obtain ⟨value,caller⟩ := returned.caller
  exact ⟨⟨value,byte_return_original_caller frame caller⟩,
    returned.vectors.trans frame.registers.vectors,returned.count,returned.counterWord,returned.buffer⟩

theorem TextPackedRawReady.callerFrame {retained : BitVec 64 → Prop}
    {data current : MachineData} {tables : Mochi.Disk.R2.Read.T} {size payload : UInt64} {pc : Int64}
    (ready : TextPackedRawReady data tables size payload ⟨current,pc⟩)
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index) : StringFrame retained data current := by
  obtain ⟨memory,vectors,registers,logical⟩ := ready
  refine ⟨⟨rfl,vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact congrArg (fun regs => regs.rsp) registers
  · exact congrArg (fun regs => regs.rbx) registers
  · exact congrArg (fun regs => regs.rbp) registers
  · exact congrArg (fun regs => regs.r12) registers
  · exact congrArg (fun regs => regs.r13) registers
  · exact congrArg (fun regs => regs.r14) registers
  · exact congrArg (fun regs => regs.r15) registers
  · intro address member
    rw [memory]
    exact text_packed_entry_frame retained data savesSeparate localsSeparate address member

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_slice_prologue_memory
#print axioms Mochi.Machine.Mread.byte_return_original_caller
#print axioms Mochi.Machine.Mread.BufferedSliceReturn.originalCaller
#print axioms Mochi.Machine.Mread.TextPackedRawReady.callerFrame
