import MochiMread.TextOutputBridge

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_flush_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+65⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually textMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+50⟩,world⟩ := by
  let preparedPost := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.regs.rax=231 ∧ state.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+65) preparedPost 4 ⟨data,base+50⟩ := by
    apply flush_exit_prepare_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+65) 0 preparedPost code (by
        intro offset member
        have small : offset < 65 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 65 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := text_kernel_cpu_block_world (base+65) preparedPost 4 ⟨data,base+50⟩ world live prepared
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+65 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec flushBytes := by simpa only [memory] using code
  refine .step _ _ (text_output_exit_step ⟨⟨current,base+65⟩,world⟩ _ number
    (output_exit_three_step current base world live currentCode number status (admission current))) ?_
  intro final result
  exact .done final result

theorem text_flush_bad_response_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+65⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually textMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+45⟩,world⟩ := by
  have classified : runsWith (optionalCpuEngine kernelCpu) (base+50)
      (fun state => state.data.dmem=data.dmem) 2 ⟨data,base+45⟩ := by
    apply flush_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+50) 0 _ code
      ⟨relative_pc_ne base 45 50 (by decide) (by decide) (by decide),
       relative_pc_ne base 48 50 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simpa only [bad,↓reduceIte,runsWith] using memory
  have reached := text_kernel_cpu_block_world (base+50) _ 2 ⟨data,base+45⟩ world live classified
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+50 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  have currentCode : BytesAt current.dmem base.toBitVec flushBytes := by simpa only [memory] using code
  exact text_flush_exit_world current base world live currentCode admission

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_flush_exit_world
#print axioms Mochi.Machine.Mread.text_flush_bad_response_world
