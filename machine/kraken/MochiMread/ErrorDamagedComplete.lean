import MochiMread.ErrorInitialFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Both native wrappers and the complete fixed diagnostic execute from their explicit RAM resources. -/
theorem damaged_complete_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld) (old8 old16 : Int)
    (code : BytesAt data.dmem base.toBitVec readerDamagedBytes)
    (helper : BytesAt data.dmem (base+Int64.ofInt (-16)).toBitVec readerDieBytes)
    (helperOwned : ∀ i, i<readerDieBytes.length →
      owned ((base+Int64.ofInt (-16)).toBitVec+BitVec.ofNat 64 i))
    (separate : ∀ p, owned p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (slot8 : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old8)
    (slot16 : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-16#64) 8=some old16)
    (inputs : ErrorInitialFixedInputs owned (damagedDie3Data data base)
      (base+Int64.ofInt (-176)) payload errorDiagnosticBytes) :
    Eventually errorMachine
      (ErrorFixedResult (die3PrologueData (damagedDie3Data data base)) initial payload errorDiagnosticBytes)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let prepared := damagedDie3Data data base
  let entry := base+Int64.ofInt (-176)
  let post := fun state : MachineState => state.data.dmem=prepared.dmem ∧
    state.data.zmms=prepared.zmms ∧ state.data.regs=prepared.regs
  have outside : ∀ offset : Nat, offset ∈ [0,5,7,14] → base+Int64.ofNat offset≠entry := by
    intro offset member same
    have bits := congrArg Int64.toBitVec same
    simp only [entry,Int64.toBitVec_add] at bits
    have different : (Int64.ofNat offset).toBitVec≠(Int64.ofInt (-176)).toBitVec := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide
    exact different ((BitVec.add_right_inj base.toBitVec).mp bits)
  have helperOutside : ∀ offset : Nat, offset ∈ [0,2,4] →
      (base+Int64.ofInt (-16))+Int64.ofNat offset≠entry := by
    intro offset member same
    have bits := congrArg Int64.toBitVec same
    simp only [entry,Int64.toBitVec_add,BitVec.add_assoc] at bits
    have different : (Int64.ofInt (-16)).toBitVec+(Int64.ofNat offset).toBitVec≠
        (Int64.ofInt (-176)).toBitVec := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl | rfl | rfl <;> decide
    exact different ((BitVec.add_right_inj base.toBitVec).mp bits)
  have completed : runsWith (optionalCpuEngine errorCpu) entry post 7 ⟨data,base⟩ := by
    apply damaged_entry_exec owned data base entry old8 old16 0 post code helper helperOwned separate
      slot8 slot16 outside helperOutside
    intro current memory vectors registers
    change runsWith (optionalCpuEngine errorCpu) entry post 0 ⟨current,entry⟩
    rw [runsWith,if_pos rfl]
    exact ⟨memory,vectors,registers⟩
  have reached := error_cpu_block_world _ _ 7 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
  change pc=entry at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change current.dmem=prepared.dmem ∧ current.zmms=prepared.zmms ∧ current.regs=prepared.regs at facts
  obtain ⟨memory,vectors,registers⟩ := facts
  have ready := ErrorInitialFixedInputs.congr owned prepared current entry payload errorDiagnosticBytes
    inputs memory registers
  have finished := die3_initial_fixed_world owned current entry payload errorDiagnosticBytes initial ready
  apply eventually_weaken errorMachine _ _ _ ?_ finished
  intro final result
  have savedStatus : (die3PrologueData current).regs.rbp=(die3PrologueData prepared).regs.rbp := by
    simp only [die3_prologue_registers,registers]
  simpa only [ErrorFixedResult,die3ExitStatus,savedStatus] using result

end Mochi.Machine.Mread
