import MochiMread.WideOutputAgreement
import MochiMread.ChunkPendingResponses
import MochiMread.ChunkPendingExit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual inline failure preparation and Linux exit_group terminate with status 3. -/
theorem put_slice_chunk_wide_large_pending_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+117⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually wideOutputMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+102⟩,world⟩ := by
  let preparedPost := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.regs.rax=231 ∧ state.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+117) preparedPost 4 ⟨data,base+102⟩ := by
    apply put_slice_chunk_pending_exit_prepare_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+117) 0 preparedPost code (by
        intro offset member
        have small : offset<117 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 117 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := runsWith_wide_output_world (base+117) preparedPost 4 ⟨data,base+102⟩ world live prepared
  apply eventually_trans wideOutputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+117 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [memory] using code
  have ended := wide_output_exit_step_at current (base+117) world live
    (put_slice_chunk_syscall_fetch_117 _ base currentCode) number (admission current)
  refine .step _ _ ended ?_
  intro final result
  refine Eventually.done final ?_
  exact ⟨by simpa only [status,show (3 : UInt64).toNat%256=3 by rfl] using result.1,result.2.1⟩

/-- Zero and negative inline write replies retain their exact output prefix and follow the native failure branch. -/
theorem put_slice_chunk_wide_large_pending_bad_response_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+117⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually wideOutputMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+97⟩,world⟩ := by
  have classified : runsWith (optionalCpuEngine kernelCpu) (base+102)
      (fun state => state.data.dmem=data.dmem) 2 ⟨data,base+97⟩ := by
    apply put_slice_chunk_pending_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+102) 0 _ code
      ⟨relative_pc_ne base 97 102 (by decide) (by decide) (by decide),
       relative_pc_ne base 100 102 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simpa only [bad,↓reduceIte,runsWith] using memory
  have reached := runsWith_wide_output_world (base+102) _ 2 ⟨data,base+97⟩ world live classified
  apply eventually_trans wideOutputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+102 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  have currentCode : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [memory] using code
  exact put_slice_chunk_wide_large_pending_exit_world current base world live currentCode admission

end Mochi.Machine.Mread
