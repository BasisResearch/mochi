import MochiMread.PutSliceBufferedTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A representative of the final-copy arguments with zero pending count and the entire bounded remainder selected. -/
def putSliceFlushedCopyData (data : MachineData) : MachineData :=
  {data with regs := {data.regs with rcx := data.regs.r9,rdx := 0}}

/-- The final-copy contract transfers through the actual syscall clobbers while retaining all its physical inputs and caller frame. -/
theorem BufferedSliceTailInputs.transfer {retained owned data current base stop selected touched}
    (inputs : BufferedSliceTailInputs retained owned data current base stop selected touched)
    (target : MachineData) (frame : WordFrame current target)
    (r8 : target.regs.r8=current.regs.r8) (r9 : target.regs.r9=current.regs.r9)
    (r10 : target.regs.r10=current.regs.r10)
    (chunk : target.regs.rcx=target.regs.r9) (empty : target.regs.rdx=0) :
    BufferedSliceTailInputs retained owned data target base stop selected touched := by
  refine
    { code := ?_
      codeOwned := inputs.codeOwned
      source := ?_
      sourceOwned := ?_
      countOwned := inputs.countOwned
      stableOwned := inputs.stableOwned
      copySeparate := inputs.copySeparate
      countSeparate := inputs.countSeparate
      original := ?_
      saved := ?_
      caller := ?_
      count := ?_
      counterWord := ?_
      buffer := ?_
      sizeEq := ?_
      allCopied := chunk.symm
      empty := empty
      positive := inputs.positive
      bounded := inputs.bounded
      writable := ?_
      stackOwned := inputs.stackOwned
      returnWord := inputs.returnWord
      outside := inputs.outside }
  · simpa only [frame.memory] using inputs.code
  · simpa only [frame.memory,r8] using inputs.source
  · simpa only [r8] using inputs.sourceOwned
  · simpa only [frame.memory] using inputs.original
  · simpa only [frame.memory] using inputs.saved
  · exact ⟨rfl,frame.vectors.trans inputs.caller.vectors,frame.stack.trans inputs.caller.stack,
      frame.rbx.trans inputs.caller.rbx,frame.rbp.trans inputs.caller.rbp,
      frame.r12.trans inputs.caller.r12,frame.r13.trans inputs.caller.r13,
      frame.r14.trans inputs.caller.r14,frame.r15.trans inputs.caller.r15⟩
  · simpa only [frame.memory] using inputs.count
  · simpa only [frame.memory] using inputs.counterWord
  · simpa only [r10] using inputs.buffer
  · rw [chunk,r9,inputs.allCopied]
    exact inputs.sizeEq
  · simpa only [frame.memory] using inputs.writable

/-- The four actual post-flush instructions transfer the complete logical copy contract to the real native continuation. -/
theorem put_slice_flushed_tail_exec {retained owned data flushing base stop selected touched}
    (inputs : BufferedSliceTailInputs retained owned data (putSliceFlushedCopyData flushing) base stop selected touched)
    (current : MachineData) (frame : WordFrame flushing current)
    (r8 : current.regs.r8=flushing.regs.r8) (r9 : current.regs.r9=flushing.regs.r9)
    (r10 : current.regs.r10=flushing.regs.r10) (empty : current.regs.rdx=0) :
    runsWith (optionalCpuEngine errorCpu) (base+304)
      (fun state => BufferedSliceTailInputs retained owned data state.data base stop selected touched)
      4 ⟨current,base+438⟩ := by
  have code : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [frame.memory,putSliceFlushedCopyData] using inputs.code
  have amount : flushing.regs.r9.toNat=selected.size := inputs.sizeEq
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
    (by rw [r9,amount]; exact inputs.bounded)
  intro target memory vectors registers
  have targetFrame : WordFrame (putSliceFlushedCopyData flushing) target :=
    ⟨memory.trans frame.memory,vectors.trans frame.vectors,
      by simpa only [registers,putSliceFlushedCopyData] using frame.stack,
      by simpa only [registers,putSliceFlushedCopyData] using frame.rbx,
      by simpa only [registers,putSliceFlushedCopyData] using frame.rbp,
      by simpa only [registers,putSliceFlushedCopyData] using frame.r12,
      by simpa only [registers,putSliceFlushedCopyData] using frame.r13,
      by simpa only [registers,putSliceFlushedCopyData] using frame.r14,
      by simpa only [registers,putSliceFlushedCopyData] using frame.r15⟩
  have actual := inputs.transfer target targetFrame
    (by simpa only [registers,putSliceFlushedCopyData] using r8)
    (by simpa only [registers,putSliceFlushedCopyData] using r9)
    (by simpa only [registers,putSliceFlushedCopyData] using r10)
    (by rw [registers]) (by simpa only [registers] using empty)
  exact runsWith_stop (optionalCpuEngine errorCpu) (base+304)
    (fun state => BufferedSliceTailInputs retained owned data state.data base stop selected touched)
    0 ⟨target,base+304⟩ rfl actual

end Mochi.Machine.Mread
