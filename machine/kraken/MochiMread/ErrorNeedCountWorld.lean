import MochiMread.ErrorNeedCountInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A malformed mapped count follows its real word read and both wrapper calls through the complete diagnostic exit. -/
theorem need_count_damage_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size tablePointer count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : NeedCountDamageInputs retained owned data base size tablePointer count pending) :
    Eventually errorMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let projected := needCountDamageProjection data size tablePointer count
  let post := fun state : MachineState => DamagedInitialResources owned state.data (base-32) pending
  obtain ⟨old,slot⟩ := inputs.slot
  have completed : runsWith (optionalCpuEngine errorCpu) (base-32) post 13 ⟨data,base⟩ := by
    apply need_count_bad_called_exec _ error_scalar_executor retained data base (base-32)
      size tablePointer count old 0 post inputs.code inputs.helperCode inputs.codeOwned inputs.helperOwned
      inputs.headerOwned inputs.disjoint (by
        intro offset member
        apply need_count_damage_outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega) (need_count_damage_helper_outside base) inputs.sizeWord inputs.pointerWord
      inputs.headerWord inputs.long inputs.invalid slot
    intro current memory vectors registers kept
    have callFrame := nearCallData_memory retained current (base+42) (by
      simpa only [registers] using inputs.disjoint)
    have frame : ∀ p, DamagedInitialRead owned projected (base-32) p →
        (nearCallData current (base+42)).dmem.get? p=projected.dmem.get? p := by
      intro p member
      have protectedByte := inputs.handlerOwned p member
      exact (callFrame p protectedByte).trans (kept p protectedByte)
    have calledRegisters : (nearCallData current (base+42)).regs=projected.regs := by
      simp only [nearCallData,eqCallData,projected,needCountDamageProjection,registers]
    have ready := DamagedInitialResources.memoryFrame owned projected (nearCallData current (base+42))
      (base-32) pending inputs.handler frame calledRegisters
    rw [runsWith,if_pos rfl]
    exact ready
  have reached := error_cpu_block_world _ _ 13 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,resources,sameWorld⟩
  change pc=base-32 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact damaged_initial_world owned current (base-32) pending initial resources

/-- Every finite CPU or Linux prefix of malformed-count validation and its actual diagnostic is safe. -/
theorem need_count_damage_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size tablePointer count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : NeedCountDamageInputs retained owned data base size tablePointer count pending) :
    ∀ steps, safePrefix errorMachine (ErrorDamagedResult initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (need_count_damage_world retained owned data base size tablePointer count pending initial inputs)

/-- The whole malformed-count path has an inhabited final result. -/
theorem need_count_damage_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size tablePointer count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : NeedCountDamageInputs retained owned data base size tablePointer count pending) :
    ∃ final, ErrorDamagedResult initial pending final :=
  error_eventually_witness _ _ (need_count_damage_world retained owned data base size tablePointer count pending initial inputs)

end Mochi.Machine.Mread
