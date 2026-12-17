import MochiMread.TextDiagnosticFixed

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_die3_initial_fixed_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorInitialFixedInputs owned data base payload text) :
    Eventually textMachine (ErrorFixedResult (die3PrologueData data) initial payload text)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let post := fun state : MachineState => state.data.dmem=(die3PrologueData data).dmem ∧
    state.data.zmms=(die3PrologueData data).zmms ∧ state.data.regs=(die3PrologueData data).regs
  obtain ⟨old8,slot8⟩ := inputs.slots 8 (by decide)
  obtain ⟨old16,slot16⟩ := inputs.slots 16 (by decide)
  obtain ⟨old24,slot24⟩ := inputs.slots 24 (by decide)
  have completed : runsWith (optionalCpuEngine errorCpu) (base+15) post 7 ⟨data,base⟩ := by
    apply die3_prologue_exec (ErrorBufferOwned owned base) data base (base+15) old8 old16 old24 0 post
      inputs.physical.flush.code (fun i bounded => Or.inl (inputs.physical.codeOwned i bounded))
      inputs.separate slot8 slot16 slot24 (by
        intro offset member
        have bound : offset<15 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 15 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := text_error_cpu_block_world _ _ 7 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
  change pc=base+15 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change current.dmem=(die3PrologueData data).dmem ∧ current.zmms=(die3PrologueData data).zmms ∧
    current.regs=(die3PrologueData data).regs at facts
  obtain ⟨memory,vectors,registers⟩ := facts
  have ready := die3_prologue_fixed_inputs owned data current base payload text inputs.physical
    inputs.separate inputs.countSeparate memory registers
  have finished := text_die3_fixed_world owned current base payload text initial ready
  apply eventually_weaken textMachine _ _ _ ?_ finished
  intro final result
  have status : current.regs.rbp=(die3PrologueData data).regs.rbp := by rw [registers]
  simpa only [ErrorFixedResult,die3ExitStatus,status] using result

theorem text_die3_initial_fixed_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorInitialFixedInputs owned data base payload text) :
    ∀ count, safePrefix textMachine (ErrorFixedResult (die3PrologueData data) initial payload text) count
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_die3_initial_fixed_world owned data base payload text initial inputs)

theorem text_die3_initial_fixed_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorInitialFixedInputs owned data base payload text) :
    ∃ final, ErrorFixedResult (die3PrologueData data) initial payload text final :=
  text_eventually_witness _ _ (text_die3_initial_fixed_world owned data base payload text initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_die3_initial_fixed_world
#print axioms Mochi.Machine.Mread.text_die3_initial_fixed_safe
#print axioms Mochi.Machine.Mread.text_die3_initial_fixed_witness
