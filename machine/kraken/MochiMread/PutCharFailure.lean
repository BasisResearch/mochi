import MochiMread.PutCharFullCpu

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

theorem put_char_syscall_fetch_67 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) : fetch mem (base+67)=true := by
  apply fetch_exact
  · have byte := code 67 (by decide)
    change mem.get? (base.toBitVec+67#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (67 : Int64).toBitVec=67#64 by rfl] using byte
  · have byte := code 68 (by decide)
    have address : (base+67).toBitVec+1=base.toBitVec+68#64 := by
      simp only [Int64.toBitVec_add,show (67 : Int64).toBitVec=67#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

theorem put_char_syscall_fetch_114 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) : fetch mem (base+114)=true := by
  apply fetch_exact
  · have byte := code 114 (by decide)
    change mem.get? (base.toBitVec+114#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (114 : Int64).toBitVec=114#64 by rfl] using byte
  · have byte := code 115 (by decide)
    have address : (base+114).toBitVec+1=base.toBitVec+115#64 := by
      simp only [Int64.toBitVec_add,show (114 : Int64).toBitVec=114#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

/-- The actual failure preparation and current syscall terminate with status three. -/
theorem put_char_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+114⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually outputMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+99⟩,world⟩ := by
  let preparedPost := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.regs.rax=231 ∧ state.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+114) preparedPost 4 ⟨data,base+99⟩ := by
    apply put_char_exit_prepare_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+114) 0 preparedPost code (by
        intro offset member
        have small : offset < 114 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 114 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := runsWith_output_world (base+114) preparedPost 4 ⟨data,base+99⟩ world live prepared
  apply eventually_trans outputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+114 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec putCharBytes := by simpa only [memory] using code
  have exited := output_exit_step_at current (base+114) world live (put_char_syscall_fetch_114 current.dmem base currentCode)
    number (admission current)
  refine .step _ _ exited ?_
  rintro final ⟨terminal,sameOutput,sameCpu⟩
  exact .done final ⟨by
    simpa only [status,show (3 : UInt64).toNat%256=3 by decide] using terminal,sameOutput⟩

/-- Zero and negative write replies execute the true branch and real terminal syscall. -/
theorem put_char_bad_response_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+114⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually outputMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+69⟩,world⟩ := by
  let testedPost := fun state : MachineState => state.data.dmem=data.dmem
  have tested : runsWith (optionalCpuEngine kernelCpu) (base+99) testedPost 2 ⟨data,base+69⟩ := by
    apply put_char_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor data base (base+99)
      0 testedPost code ⟨relative_pc_ne base 69 99 (by decide) (by decide) (by decide),
        relative_pc_ne base 72 99 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simp only [bad,↓reduceIte,runsWith]
    exact memory
  have reached := runsWith_output_world (base+99) testedPost 2 ⟨data,base+69⟩ world live tested
  apply eventually_trans outputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+99 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  exact put_char_exit_world current base world live (by simpa only [memory] using code) admission

end Mochi.Machine.Mread.Syscall
