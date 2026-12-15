import MochiMread.WideOutputAgreement
import MochiMread.PutSliceInlineFinish
import MochiMread.BufferedAdviceWideInlineContract

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A final positive write reaches the actual inline continuation with the full RAM and copy-argument frame. -/
theorem put_slice_advised_wide_inline_finish_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceInlineResources caller base payload)
    (data : MachineData) (output : OutputWorld)
    (frame : WordFrame caller data)
    (r8 : data.regs.r8=caller.regs.r8) (r9 : data.regs.r9=caller.regs.r9)
    (r10 : data.regs.r10=caller.regs.r10) (descriptor : data.regs.rdi=1)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (pointer : data.regs.rsi+data.regs.rax=UInt64.ofBitVec
      ((base+2119808).toBitVec+BitVec.ofNat 64 payload.size))
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually wideOutputMachine (PutSliceInlineResult caller initial payload base)
      ⟨⟨data,base+421⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [frame.memory] using resources.code
  let post := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
      state.data.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := 0}
  have completed : runsWith (optionalCpuEngine kernelCpu) (base+438) post 5 ⟨data,base+421⟩ := by
    apply put_slice_flush_final_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+438) 0 post code (by
        intro offset member
        have small : offset<438 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 438 (by omega) (by decide) (by omega))
      positive signed allWritten
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := runsWith_wide_output_world (base+438) post 5 ⟨data,base+421⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken wideOutputMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  apply Or.inl
  refine ⟨position,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · simpa only [registers] using r8
  · simpa only [registers] using r9
  · simpa only [registers] using r10
  · rw [registers]
  · simpa only [registers] using pointer
  · simpa only [registers] using descriptor

end Mochi.Machine.Mread
