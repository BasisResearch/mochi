import MochiMread.ErrorPrologueFixedInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Original RAM resources and native prologue arguments, before any instruction executes. -/
structure ErrorInitialFixedInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) : Prop where
  physical : ErrorFixedInputs owned {data with regs := (die3PrologueData data).regs} base payload text
  separate : ∀ p, ErrorBufferOwned owned base p → ∀ offset : Nat, offset ∈ [8,16,24] → ∀ i, i<8 →
    p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i
  countSeparate : ∀ i, i<8 → ∀ offset : Nat, offset ∈ [8,16,24] → ∀ j, j<8 →
    (base+2121056).toBitVec+BitVec.ofNat 64 i≠
      data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j
  slots : ∀ offset : Nat, offset ∈ [8,16,24] →
    ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=some old

/-- The complete fixed diagnostic executes from initial native RAM and all three actual prologue saves. -/
theorem die3_initial_fixed_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorInitialFixedInputs owned data base payload text) :
    Eventually errorMachine (ErrorFixedResult (die3PrologueData data) initial payload text)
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
  have reached := error_cpu_block_world _ _ 7 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans errorMachine _ _ _ reached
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
  have finished := die3_fixed_world owned current base payload text initial ready
  apply eventually_weaken errorMachine _ _ _ ?_ finished
  intro final result
  have status : current.regs.rbp=(die3PrologueData data).regs.rbp := by rw [registers]
  simpa only [ErrorFixedResult,die3ExitStatus,status] using result

/-- Every finite native CPU or Linux prefix of the complete fixed diagnostic is safe. -/
theorem die3_initial_fixed_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorInitialFixedInputs owned data base payload text) :
    ∀ count, safePrefix errorMachine (ErrorFixedResult (die3PrologueData data) initial payload text) count
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (die3_initial_fixed_world owned data base payload text initial inputs)

/-- The complete fixed diagnostic has an inhabited final native exit result. -/
theorem die3_initial_fixed_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorInitialFixedInputs owned data base payload text) :
    ∃ final, ErrorFixedResult (die3PrologueData data) initial payload text final :=
  error_eventually_witness _ _ (die3_initial_fixed_world owned data base payload text initial inputs)

end Mochi.Machine.Mread
