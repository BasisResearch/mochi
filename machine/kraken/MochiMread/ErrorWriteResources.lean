import MochiMread.ErrorAdvance

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

def die3ExitStatus (data : MachineData) : Nat :=
  (UInt64.ofBitVec ((data.regs.rbp.toBitVec.take 32).signExtend 64)).toNat%256

theorem die3_exit_status_frame (caller data : MachineData) (frame : WordFrame caller data) :
    die3ExitStatus data=die3ExitStatus caller := by simp only [die3ExitStatus,frame.rbp]

theorem die3_exit_status_four (data : MachineData) (status : data.regs.rbp=4) :
    die3ExitStatus data=4 := by rw [die3ExitStatus,status]; decide

/-- A complete diagnostic reaches its requested status. A failed write retains its exact prefix. -/
def ErrorWriteResult (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (final : WorldState ProcessWorld) : Prop :=
  (final.world.status=some (die3ExitStatus caller) ∧ final.world.output.stdout=initial.stdout ∧
    final.world.output.stderr.toList=initial.stderr.toList++payload.toList) ∨
  (final.world.status=some 3 ∧ final.world.output.stdout=initial.stdout ∧
    ∃ sent, sent≤payload.size ∧ final.world.output.stderr.toList=initial.stderr.toList++payload.toList.take sent)

/-- The native stable diagnostic buffer and explicit Linux admission for its three syscall sites. -/
structure ErrorWriteResources (caller : MachineData) (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec readerDie3Bytes
  payloadRead : BytesAt caller.dmem (base+2121088).toBitVec payload.toList
  limit : payload.size≤65536
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [109,131,148] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The exact pending pointer, byte count and observed prefix at the next real stderr write. -/
structure ErrorWriteLoop (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+109
  frame : WordFrame caller state.cpu.data
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=2
  count : state.cpu.data.regs.rdx.toNat=remaining
  pointer : state.cpu.data.regs.rsi=UInt64.ofBitVec ((base+2121088).toBitVec+BitVec.ofNat 64 done)
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout=initial.stdout
  stderr : state.world.output.stderr.toList=initial.stderr.toList++payload.toList.take done

/-- Zero or errno terminates with the already observed exact stderr prefix. -/
theorem ErrorWriteResources.failure (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (resources : ErrorWriteResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (fits : sent≤payload.size) (stdout : output.stdout=initial.stdout)
    (stderr : output.stderr.toList=initial.stderr.toList++payload.toList.take sent) :
    Eventually errorMachine (ErrorWriteResult caller initial payload)
      ⟨⟨data,base+111⟩,⟨output,none⟩⟩ := by
  have failed := die3_failed_write_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 131 (by decide))
  apply eventually_weaken errorMachine _ _ _ ?_ failed
  rintro final ⟨status,sameOutput⟩
  exact Or.inr ⟨status,by rw [sameOutput]; exact stdout,sent,fits,by rw [sameOutput]; exact stderr⟩

/-- The last positive write runs the actual pointer/count updates and requested exit. -/
theorem ErrorWriteResources.finish (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (resources : ErrorWriteResources caller base payload)
    (data : MachineData) (output : OutputWorld) (frame : WordFrame caller data)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.rdx) (stdout : output.stdout=initial.stdout)
    (stderr : output.stderr.toList=initial.stderr.toList++payload.toList) :
    Eventually errorMachine (ErrorWriteResult caller initial payload)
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
  have reached := error_cpu_block_world (base+135) post 5 ⟨data,base+111⟩ ⟨output,none⟩ rfl completed
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,currentFrame,sameWorld⟩
  change pc=base+135 at position
  subst pc
  change world=⟨output,none⟩ at sameWorld
  subst world
  change WordFrame caller current at currentFrame
  have currentCode : BytesAt current.dmem base.toBitVec readerDie3Bytes := by
    simpa only [currentFrame.memory] using resources.code
  have finished := die3_normal_exit_world current base ⟨output,none⟩ rfl currentCode
    (fun next => resources.admission next output 148 (by decide))
  apply eventually_weaken errorMachine _ _ _ ?_ finished
  rintro final ⟨status,sameOutput⟩
  apply Or.inl
  refine ⟨?_,by rw [sameOutput]; exact stdout,by rw [sameOutput]; exact stderr⟩
  change final.world.status=some (die3ExitStatus current) at status
  rw [die3_exit_status_frame caller current currentFrame] at status
  exact status

end Mochi.Machine.Mread
