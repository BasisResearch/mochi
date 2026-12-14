import MochiMread.ErrorResponse

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual failed-write exit retains every byte already observed on both streams. -/
theorem die3_failure_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+131⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually errorMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+116⟩,world⟩ := by
  let post := fun current : MachineState =>
    current.data.dmem=data.dmem ∧ current.data.regs.rax=231 ∧ current.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine errorCpu) (base+131) post 4 ⟨data,base+116⟩ := by
    apply die3_failure_prepare_exec (optionalCpuEngine errorCpu) error_scalar_executor data base (base+131)
      0 post code (by
        intro offset member
        have small : offset<131 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 131 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := error_cpu_block_world (base+131) post 4 ⟨data,base+116⟩ world live prepared
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+131 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec readerDie3Bytes := by simpa only [memory] using code
  have exited := output_exit_step_at current (base+131) world live (die3_fetch_131 current.dmem base currentCode)
    number (admission current)
  refine .step _ _ (error_output_step _ _ exited) ?_
  rintro final ⟨terminal,sameOutput,sameCpu⟩
  exact .done final ⟨by
    simpa only [status,show (3 : UInt64).toNat%256=3 by decide] using terminal,sameOutput⟩

/-- Zero or errno returns follow the actual signed native branch to exit_group3. -/
theorem die3_failed_write_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+131⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually errorMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+111⟩,world⟩ := by
  let post := fun current : MachineState => current.data.dmem=data.dmem
  have tested : runsWith (optionalCpuEngine errorCpu) (base+116) post 2 ⟨data,base+111⟩ := by
    apply die3_response_exec (optionalCpuEngine errorCpu) error_scalar_executor data base (base+116)
      0 post code ⟨relative_pc_ne base 111 116 (by decide) (by decide) (by decide),
        relative_pc_ne base 114 116 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simp only [bad,↓reduceIte,runsWith]
    exact memory
  have reached := error_cpu_block_world (base+116) post 2 ⟨data,base+111⟩ world live tested
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+116 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  exact die3_failure_exit_world current base world live (by simpa only [memory] using code) admission

/-- A complete diagnostic exits with the low-byte status passed through the emitted MOVSXD. -/
theorem die3_normal_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+148⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually errorMachine
      (fun final => final.world.status=some
        ((UInt64.ofBitVec ((data.regs.rbp.toBitVec.take 32).signExtend 64)).toNat%256) ∧
        final.world.output=world.output) ⟨⟨data,base+135⟩,world⟩ := by
  let statusValue := UInt64.ofBitVec ((data.regs.rbp.toBitVec.take 32).signExtend 64)
  let post := fun current : MachineState =>
    current.data.dmem=data.dmem ∧ current.data.regs.rax=231 ∧ current.data.regs.rdi=statusValue
  have prepared : runsWith (optionalCpuEngine errorCpu) (base+148) post 4 ⟨data,base+135⟩ := by
    apply die3_normal_prepare_exec data base (base+148) 0 post code (by
      intro offset member
      have small : offset<148 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 148 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := error_cpu_block_world (base+148) post 4 ⟨data,base+135⟩ world live prepared
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+148 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=statusValue at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec readerDie3Bytes := by simpa only [memory] using code
  have exited := output_exit_step_at current (base+148) world live (die3_fetch_148 current.dmem base currentCode)
    number (admission current)
  refine .step _ _ (error_output_step _ _ exited) ?_
  rintro final ⟨terminal,sameOutput,sameCpu⟩
  exact .done final ⟨by simpa only [status] using terminal,sameOutput⟩

end Mochi.Machine.Mread
