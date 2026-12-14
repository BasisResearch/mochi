import MochiMread.NumberFailure

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

theorem put_number_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+266⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually numberMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+251⟩,world⟩ := by
  let preparedPost := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.regs.rax=231 ∧ state.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine numberCpu) (base+266) preparedPost 4 ⟨data,base+251⟩ := by
    apply put_number_exit_prepare_exec (optionalCpuEngine numberCpu) number_scalar_executor
      data base (base+266) 0 preparedPost code (by
        intro offset member
        have small : offset < 266 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 266 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := number_cpu_block_world (base+266) preparedPost 4 ⟨data,base+251⟩ world live prepared
  apply eventually_trans numberMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+266 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec putNumberBytes := by simpa only [memory] using code
  have exited := output_exit_step_at current (base+266) world live (put_number_syscall_266 current.dmem base currentCode)
    number (admission current)
  refine .step _ _ (number_output_step _ _ exited) ?_
  rintro final ⟨terminal,sameOutput,sameCpu⟩
  exact .done final ⟨by
    simpa only [status,show (3 : UInt64).toNat%256=3 by decide] using terminal,sameOutput⟩


theorem put_number_bad_response_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+266⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually numberMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+229⟩,world⟩ := by
  let testedPost := fun state : MachineState => state.data.dmem=data.dmem
  have tested : runsWith (optionalCpuEngine numberCpu) (base+251) testedPost 2 ⟨data,base+229⟩ := by
    apply put_number_response_exec (optionalCpuEngine numberCpu) number_scalar_executor data base (base+251)
      0 testedPost code ⟨relative_pc_ne base 229 251 (by decide) (by decide) (by decide),
        relative_pc_ne base 232 251 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simp only [bad,↓reduceIte,runsWith]
    exact memory
  have reached := number_cpu_block_world (base+251) testedPost 2 ⟨data,base+229⟩ world live tested
  apply eventually_trans numberMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+251 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  exact put_number_exit_world current base world live (by simpa only [memory] using code) admission


end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_exit_world
#print axioms Mochi.Machine.Mread.put_number_bad_response_world
