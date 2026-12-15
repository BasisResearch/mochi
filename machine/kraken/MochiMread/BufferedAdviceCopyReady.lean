import MochiMread.BufferedAdviceFullStart
import MochiMread.PutSliceBufferedCopyReady

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The original full-buffer call after its actual inline flush and copy-length conditional move. -/
structure PutSliceAdvisedFullCopyReady (data entered before current : MachineData) (base : Int64)
    (counter : UInt64) (initial : OutputWorld) : Prop where
  start : PutSliceAdvisedFullStart data entered before base counter initial
  frame : WordFrame before current
  r8 : current.regs.r8=before.regs.r8
  r9 : current.regs.r9=before.regs.r9
  r10 : current.regs.r10=before.regs.r10
  chunk : current.regs.rcx=current.regs.r9
  empty : current.regs.rdx=0

/-- The actual post-write conditional move establishes the entire bounded remainder before the copy. -/
theorem put_slice_advised_full_after_flush_exec {retained owned data entered before current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSliceAdvisedFullStart data entered before base counter initial)
    (frame : WordFrame before current)
    (r8 : current.regs.r8=before.regs.r8) (r9 : current.regs.r9=before.regs.r9)
    (r10 : current.regs.r10=before.regs.r10) (empty : current.regs.rdx=0) :
    runsWith (optionalCpuEngine errorCpu) (base+304)
      (fun state => PutSliceAdvisedFullCopyReady data entered before state.data base counter initial)
      4 ⟨current,base+438⟩ := by
  have code : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    rw [frame.memory,start.memory]
    exact start.entered.code_preserved owned inputs.code inputs.codeOwned inputs.separate
  have length : current.regs.r9=data.regs.rcx := by
    rw [r9,start.registers]
    exact start.entered.length
  apply put_slice_flush_tail_exec (optionalCpuEngine errorCpu) error_scalar_executor current base (base+304)
    0 _ code (by
      intro offset member
      have bounded : offset<837 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have different : offset≠304 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 304 (by omega) (by decide) different)
    (by rw [length]; have small := inputs.small; omega)
  intro ready memory vectors registers
  exact runsWith_stop (optionalCpuEngine errorCpu) (base+304)
    (fun state => PutSliceAdvisedFullCopyReady data entered before state.data base counter initial)
    0 ⟨ready,base+304⟩ rfl
    ⟨start,⟨memory.trans frame.memory,vectors.trans frame.vectors,
      by simpa only [registers] using frame.stack,
      by simpa only [registers] using frame.rbx,
      by simpa only [registers] using frame.rbp,
      by simpa only [registers] using frame.r12,
      by simpa only [registers] using frame.r13,
      by simpa only [registers] using frame.r14,
      by simpa only [registers] using frame.r15⟩,
      by simpa only [registers] using r8,
      by simpa only [registers] using r9,
      by simpa only [registers] using r10,
      by rw [registers],by simpa only [registers] using empty⟩

/-- The represented source after the flush is exactly the old byte-array extraction. -/
theorem PutSliceAdvisedFullCopyReady.source_bytes {retained owned data entered before current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial) :
    BytesAt current.dmem current.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  have source := ready.start.entered.buffered_source_bytes inputs
  simpa only [ready.frame.memory,ready.start.memory,ready.r8,ready.start.registers] using source

/-- The actual post-flush source and length retain the original selected input ownership. -/
theorem PutSliceAdvisedFullCopyReady.source_owned {retained owned data entered before current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial) :
    ∀ index, index<current.regs.rcx.toNat → owned (current.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
  have source := ready.start.entered.buffered_source_owned inputs
  simpa only [ready.chunk,ready.r9,ready.r8,ready.start.registers] using source

/-- The actual chunk word has exactly the old selected byte-array length. -/
theorem PutSliceAdvisedFullCopyReady.selected_size {retained owned data entered before current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial) :
    current.regs.rcx.toNat=(bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat)).size := by
  rw [put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted,
    ready.chunk,ready.r9,ready.start.registers]
  exact congrArg UInt64.toNat ready.start.entered.length

end Mochi.Machine.Mread
