import MochiMread.SpanErrorLongInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Both actual long-table guards execute the word read, damaged CALL and full native diagnostic. -/
theorem span_long_damage_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanLongDamageInputs retained owned data base size payload count pending) :
    Eventually spanErrorMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let damage := base+Int64.ofInt (-704)
  let projected := spanDamageProjection data
  let post := fun state : MachineState => DamagedInitialResources owned state.data damage pending
  obtain ⟨old,slot⟩ := inputs.slot
  have completed : runsWith (optionalCpuEngine spanErrorCpu) damage post 24 ⟨data,base⟩ := by
    apply span_error_bad_header_exec _ span_error_scalar_executor retained data base damage size payload count
      old 1 post inputs.code inputs.helper inputs.codeOwned inputs.helperOwned inputs.headerOwned
      inputs.disjoint (span_error_damage_outside base) (span_error_damage_helper_outside base)
      inputs.sizeWord inputs.pointerWord inputs.headerWord slot inputs.long inputs.invalid
    intro current memory vectors stack
    have firstFrame : ∀ p, retained p → current.dmem.get? p=data.dmem.get? p := by
      rw [memory]
      exact nearCallData_memory retained data (base+65) inputs.disjoint
    have currentCode := bytesAt_frame firstFrame inputs.codeOwned inputs.code
    obtain ⟨slotValue,slotLoaded,_⟩ := nearCallData_returnPC data (base+65)
    have slotAddress : (nearCallData data (base+65)).regs.rsp.toBitVec=data.regs.rsp.toBitVec-8#64 := by
      simp only [nearCallData,eqCallData,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
    rw [slotAddress] at slotLoaded
    have currentSlot : Mem.loadInt current.dmem (current.regs.rsp.toBitVec-8#64) 8=some slotValue := by
      simpa only [memory,stack] using slotLoaded
    apply span_error_damage_call_exec _ span_error_scalar_executor current base damage slotValue 0 post
      currentCode (span_error_damage_outside base 184 (by decide)) currentSlot
    have secondFrame := nearCallData_memory retained current (base+189) (by
      simpa only [stack] using inputs.disjoint)
    have frame : ∀ p, DamagedInitialRead owned projected damage p →
        (nearCallData current (base+189)).dmem.get? p=projected.dmem.get? p := by
      intro p member
      have selected := inputs.handlerOwned p member
      exact (secondFrame p selected).trans (firstFrame p selected)
    have calledStack : (nearCallData current (base+189)).regs.rsp=projected.regs.rsp := by
      simp only [nearCallData,eqCallData,projected,spanDamageProjection,stack]
    have ready := DamagedInitialResources.stackFrame owned projected
      (nearCallData current (base+189)) damage pending inputs.handler frame calledStack
    rw [runsWith,if_pos rfl]
    exact ready
  have reached := span_error_cpu_block_world _ _ 24 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans spanErrorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,resources,sameWorld⟩
  change pc=damage at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact span_error_eventually _ _ (damaged_initial_world owned current damage pending initial resources)

/-- Every finite CPU/Linux prefix of either malformed long span branch is safe. -/
theorem span_long_damage_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanLongDamageInputs retained owned data base size payload count pending) :
    ∀ steps, safePrefix spanErrorMachine (ErrorDamagedResult initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (span_long_damage_world retained owned data base size payload count pending initial inputs)

/-- Both malformed long span branches have an inhabited native diagnostic exit. -/
theorem span_long_damage_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanLongDamageInputs retained owned data base size payload count pending) :
    ∃ final, ErrorDamagedResult initial pending final :=
  span_error_eventually_witness _ _
    (span_long_damage_world retained owned data base size payload count pending initial inputs)

end Mochi.Machine.Mread
