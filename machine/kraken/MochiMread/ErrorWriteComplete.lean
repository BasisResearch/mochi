import MochiMread.ErrorWriteEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Initial native buffer/count resources derive the entire nonempty stderr write and exit loop. -/
theorem error_write_nonempty_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : ErrorWriteResources caller base payload)
    (word : Mem.loadInt caller.dmem (base+2121056).toBitVec 8=some (payload.size : Int))
    (positive : 0<payload.size) :
    Eventually errorMachine (ErrorWriteResult caller initial payload)
      ⟨⟨caller,base+64⟩,⟨initial,none⟩⟩ := by
  let length := payload.size.toUInt64
  have size : length.toNat=payload.size := by
    apply UInt64.toNat_ofNat_of_lt'
    have bound := resources.limit
    change payload.size<2^64
    omega
  let post := fun state : MachineState =>
    WordFrame caller state.data ∧ state.data.regs.rdx.toNat=payload.size ∧
      state.data.regs.rsi=UInt64.ofBitVec (base+2121088).toBitVec ∧
      state.data.regs.rdi=2 ∧ state.data.regs.rax=1
  have prepared : runsWith (optionalCpuEngine errorCpu) (base+109) post 7 ⟨caller,base+64⟩ := by
    apply die3_output_prepare_exec (optionalCpuEngine errorCpu) error_scalar_executor caller base (base+109)
      length 0 post resources.code (by
        intro offset member
        have small : offset<109 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 109 (by omega) (by decide) (by omega))
      (by simpa only [size] using word) (by simpa only [size] using positive)
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    refine ⟨⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩,?_,?_,?_,?_⟩
    · rw [registers]
      exact size
    · rw [registers]
    · rw [registers]
    · rw [registers]
  have reached := error_cpu_block_world (base+109) post 7 ⟨caller,base+64⟩ ⟨initial,none⟩ rfl prepared
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
  change pc=base+109 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change WordFrame caller current ∧ current.regs.rdx.toNat=payload.size ∧
    current.regs.rsi=UInt64.ofBitVec (base+2121088).toBitVec ∧ current.regs.rdi=2 ∧ current.regs.rax=1 at facts
  obtain ⟨frame,count,pointer,descriptor,number⟩ := facts
  apply error_write_loop_world caller initial payload base resources payload.size 0
    ⟨⟨current,base+109⟩,⟨initial,none⟩⟩ positive
  exact ⟨rfl,frame,number,descriptor,count,by simpa using pointer,by omega,rfl,rfl,by simp⟩

/-- Every admitted CPU or Linux transition supplies an inhabited successor. -/
theorem error_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : errorMachine state post) : ∃ final, post final := by
  obtain ⟨live,dispatch⟩ := step
  cases selected : errorCpu state.cpu with
  | some effects =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨cpu,result⟩ := effects_all_witness effects _ dispatch
    exact ⟨⟨cpu,state.world⟩,result⟩
  | none =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨opcode,⟨input,current,pending,mode⟩,replies⟩ := dispatch
    obtain ⟨⟨outcome,transition⟩,results⟩ := replies input current pending mode
    exact ⟨completeKernel state.cpu outcome,results outcome transition⟩

theorem error_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually errorMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := error_machine_witness initial middle transition
    exact induction next result

/-- Every finite prefix of the complete nonempty diagnostic writer is safe. -/
theorem error_write_nonempty_safe (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : ErrorWriteResources caller base payload)
    (word : Mem.loadInt caller.dmem (base+2121056).toBitVec 8=some (payload.size : Int))
    (positive : 0<payload.size) :
    ∀ count, safePrefix errorMachine (ErrorWriteResult caller initial payload) count
      ⟨⟨caller,base+64⟩,⟨initial,none⟩⟩ := by
  exact eventually_safe_prefixes (error_write_nonempty_world caller initial payload base resources word positive)

/-- The complete nonempty writer has an inhabited final result. -/
theorem error_write_nonempty_witness (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : ErrorWriteResources caller base payload)
    (word : Mem.loadInt caller.dmem (base+2121056).toBitVec 8=some (payload.size : Int))
    (positive : 0<payload.size) :
    ∃ final, ErrorWriteResult caller initial payload final := by
  exact error_eventually_witness _ _ (error_write_nonempty_world caller initial payload base resources word positive)

end Mochi.Machine.Mread
