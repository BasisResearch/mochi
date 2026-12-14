import MochiMread.NumberBufferCore

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Both native stores retain the selected RAM and every System V callee-saved register. -/
theorem NumberInserted.callerFrame {owned caller before base length byte current}
    (frame : StringFrame owned caller before)
    (inserted : NumberInserted owned before base length byte current) :
    StringFrame owned caller current.data := by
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

/-- Insertion consumes one descending source byte and represents exactly ByteArray.push. -/
theorem NumberBufferCore.inserted {owned caller base byte rest before current}
    (input : NumberBufferCore owned caller base (byte::rest) before)
    (length : UInt64) (payload : ByteArray)
    (inserted : NumberInserted owned before base length byte current)
    (shortBuffer : length.toNat < 65536) (size : payload.size=length.toNat)
    (loaded : BytesAt before.dmem (base+2121488).toBitVec payload.toList) :
    NumberBufferInput owned caller base rest (payload.push byte) current.data := by
  obtain ⟨memory,vectors,registers,kept⟩ := inserted
  have shiftedOwned := number_reverse_tail_owned owned before.regs.r8.toBitVec byte rest input.sourceOwned
  have shiftedSource := number_reverse_tail before.dmem before.regs.r8.toBitVec byte rest input.source
  have afterSource := number_reverse_frame kept shiftedOwned shiftedSource
  refine ⟨⟨NumberInserted.callerFrame input.frame ⟨memory,vectors,registers,kept⟩,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_⟩
  · rw [memory]
    exact put_number_buffer_mapped before.dmem base length byte input.mapped
  · simpa only [registers] using input.bufferRegister
  · simpa only [registers,UInt64.toBitVec_sub,show (1 : UInt64).toBitVec=1#64 by rfl] using afterSource
  · simpa only [registers,UInt64.toBitVec_sub,show (1 : UInt64).toBitVec=1#64 by rfl] using shiftedOwned
  · simp only [registers]
    change before.regs.r8.toBitVec-1#64=before.regs.r10.toBitVec+BitVec.ofNat 64 rest.length
    rw [input.position]
    simp only [List.length_cons,BitVec.ofNat_add,show BitVec.ofNat 64 1=1#64 by rfl]
    rw [←BitVec.add_assoc,BitVec.add_sub_cancel]
  · simpa only [registers] using input.sentinel
  · have bounded := input.bounded
    simp only [List.length_cons] at bounded
    omega
  · rw [memory]
    exact put_number_append_array before.dmem base length payload byte shortBuffer size loaded
  · rw [memory]
    simpa only [ByteArray.size_push,size] using put_number_count_word before.dmem base length byte shortBuffer
  · simp only [registers,ByteArray.size_push,size,UInt64.toNat_add,show (1 : UInt64).toNat=1 by rfl]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [ByteArray.size_push,size]
    omega

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberInserted.callerFrame
#print axioms Mochi.Machine.Mread.NumberBufferCore.inserted
