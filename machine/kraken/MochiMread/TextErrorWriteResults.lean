import MochiMread.TextErrorExitWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_error_write_failure (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (resources : ErrorWriteResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (fits : sent≤payload.size) (stdout : output.stdout=initial.stdout)
    (stderr : output.stderr.toList=initial.stderr.toList++payload.toList.take sent) :
    Eventually textMachine (ErrorWriteResult caller initial payload)
      ⟨⟨data,base+111⟩,⟨output,none⟩⟩ := by
  have failed := text_die3_failed_write_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 131 (by decide))
  apply eventually_weaken textMachine _ _ _ ?_ failed
  rintro final ⟨status,sameOutput⟩
  exact Or.inr ⟨status,by rw [sameOutput]; exact stdout,sent,fits,by rw [sameOutput]; exact stderr⟩

theorem text_error_write_finish (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (resources : ErrorWriteResources caller base payload)
    (data : MachineData) (output : OutputWorld) (frame : WordFrame caller data)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.rdx) (stdout : output.stdout=initial.stdout)
    (stderr : output.stderr.toList=initial.stderr.toList++payload.toList) :
    Eventually textMachine (ErrorWriteResult caller initial payload)
      ⟨⟨data,base+111⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec readerDie3Bytes := by simpa only [frame.memory] using resources.code
  let post := fun state : MachineState => WordFrame caller state.data
  have completed : runsWith (optionalCpuEngine errorCpu) (base+135) post 5 ⟨data,base+111⟩ := by
    apply die3_positive_advance_exec (optionalCpuEngine errorCpu) error_scalar_executor data base (base+135)
      0 post code (by
        intro offset member
        have small : offset<135 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 135 (by omega) (by decide) (by omega)) positive signed
    intro current memory vectors registers
    simp only [allWritten,BitVec.sub_self,↓reduceIte,runsWith]
    exact ⟨memory.trans frame.memory,vectors.trans frame.vectors,
      by simpa only [registers] using frame.stack,by simpa only [registers] using frame.rbx,
      by simpa only [registers] using frame.rbp,by simpa only [registers] using frame.r12,
      by simpa only [registers] using frame.r13,by simpa only [registers] using frame.r14,
      by simpa only [registers] using frame.r15⟩
  have reached := text_error_cpu_block_world (base+135) post 5 ⟨data,base+111⟩ ⟨output,none⟩ rfl completed
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,currentFrame,sameWorld⟩
  change pc=base+135 at position
  subst pc
  change world=⟨output,none⟩ at sameWorld
  subst world
  change WordFrame caller current at currentFrame
  have currentCode : BytesAt current.dmem base.toBitVec readerDie3Bytes := by
    simpa only [currentFrame.memory] using resources.code
  have finished := text_die3_normal_exit_world current base ⟨output,none⟩ rfl currentCode
    (fun next => resources.admission next output 148 (by decide))
  apply eventually_weaken textMachine _ _ _ ?_ finished
  rintro final ⟨status,sameOutput⟩
  apply Or.inl
  refine ⟨?_,by rw [sameOutput]; exact stdout,by rw [sameOutput]; exact stderr⟩
  change final.world.status=some (die3ExitStatus current) at status
  rw [die3_exit_status_frame caller current currentFrame] at status
  exact status

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_error_write_failure
#print axioms Mochi.Machine.Mread.text_error_write_finish
