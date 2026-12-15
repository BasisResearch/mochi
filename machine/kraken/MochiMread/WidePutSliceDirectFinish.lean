import MochiMread.WideOutputAgreement
import MochiMread.WidePutSliceDirectContract

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The final direct-write response executes all six instructions through the epilogue branch. -/
theorem put_slice_wide_direct_finish_world (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (resources : PutSliceWideDirectResources caller base source payload)
    (data : MachineData) (output : OutputWorld) (frame : WordFrame caller data)
    (r10 : data.regs.r10=caller.regs.r10) (descriptor : data.regs.rdi=1)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.r9)
    (cursor : data.regs.r8+data.regs.rax=UInt64.ofBitVec
      (source.toBitVec+BitVec.ofNat 64 payload.size))
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually wideOutputMachine (PutSliceWideDirectResult caller initial source payload base)
      ⟨⟨data,base+795⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [frame.memory] using resources.code
  let post := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
      state.data.regs={data.regs with r8 := data.regs.r8+data.regs.rax,r9 := 0}
  have completed : runsWith (optionalCpuEngine kernelCpu) (base+631) post 6 ⟨data,base+795⟩ := by
    apply put_slice_large_direct_final_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+631) 0 post code (by
        intro offset member
        have small : offset<837 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        have different : offset≠631 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 631 (by omega) (by decide) different)
      positive signed allWritten
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := runsWith_wide_output_world (base+631) post 6 ⟨data,base+795⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken wideOutputMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  apply Or.inl
  refine ⟨position,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact stdout
  · rw [sameWorld]
    exact stderr
  · exact ⟨memory.trans frame.memory,vectors.trans frame.vectors,
      by simpa only [registers] using frame.stack,
      by simpa only [registers] using frame.rbx,
      by simpa only [registers] using frame.rbp,
      by simpa only [registers] using frame.r12,
      by simpa only [registers] using frame.r13,
      by simpa only [registers] using frame.r14,
      by simpa only [registers] using frame.r15⟩
  · simpa only [registers] using r10
  · rw [registers]
  · simpa only [registers] using cursor
  · simpa only [registers] using descriptor

end Mochi.Machine.Mread
