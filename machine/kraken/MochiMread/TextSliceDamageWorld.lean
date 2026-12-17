import MochiMread.PutSliceDamageInputs
import MochiMread.TextDamagedWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Either malformed slice guard executes all four PUSHs, its real branch/CALL and the complete diagnostic. -/
theorem text_slice_damage_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceDamageInputs retained owned data base pending) :
    Eventually textMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let damage := base-1104
  let prepared := putSlicePrologueData data
  let projected := putSliceDamageProjection data
  let post := fun state : MachineState => DamagedInitialResources owned state.data damage pending
  have separate : ∀ p, retained p → ∀ offset : Nat, offset ∈ [8,16,24,32] →
      ∀ i, i<8 → p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i := by
    intro p member offset listed i bounded
    apply inputs.separate p member offset _ i bounded
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
    omega
  have preparedFrame := put_slice_prologue_frame retained data separate
  have preparedCode := bytesAt_frame preparedFrame inputs.codeOwned inputs.code
  have slotsAfter := put_slice_prologue_stack_words data inputs.slots
  obtain ⟨old,slotAfter⟩ := slotsAfter 0 (by decide)
  have completed : runsWith (optionalCpuEngine errorCpu) damage post 11 ⟨data,base⟩ := by
    apply put_slice_prologue_exec retained data base damage 7 post inputs.code inputs.codeOwned separate inputs.slots
      (by
        intro offset listed
        apply put_slice_damage_outside base
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega)
    apply put_slice_bad_guards_exec _ error_scalar_executor prepared base damage 1 post preparedCode
      (by
        intro offset listed
        apply put_slice_damage_outside base
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega)
      (by simpa only [prepared,put_slice_prologue_registers] using inputs.invalid)
    intro current memory vectors stack
    apply put_slice_call_832_exec _ error_scalar_executor current base damage old 0 post
      (by simpa only [memory] using preparedCode) (put_slice_damage_outside base 832 (by decide))
      (by simpa only [memory,stack,PutSliceStackWords,prepared] using slotAfter)
    have callSlot : current.regs.rsp.toBitVec-8#64=data.regs.rsp.toBitVec-40#64 := by
      rw [stack]
      change (putSlicePrologueData data).regs.rsp.toBitVec-8#64=_
      rw [put_slice_prologue_registers]
      simp only [UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.sub_sub]
      rfl
    have callFrame := nearCallData_memory retained current (base+837) (by
      intro p member i bounded
      rw [callSlot]
      exact inputs.separate p member 40 (by decide) i bounded)
    have frame : ∀ p, DamagedInitialRead owned projected damage p →
        (nearCallData current (base+837)).dmem.get? p=projected.dmem.get? p := by
      intro p member
      have selected := inputs.handlerOwned p member
      exact (callFrame p selected).trans
        ((congrArg (fun mem => mem.get? p) memory).trans (preparedFrame p selected))
    have calledStack : (nearCallData current (base+837)).regs.rsp=projected.regs.rsp := by
      simp only [nearCallData,eqCallData,projected,putSliceDamageProjection,stack,
        prepared,put_slice_prologue_registers]
    have ready := DamagedInitialResources.stackFrame owned projected (nearCallData current (base+837))
      damage pending inputs.handler frame calledStack
    change runsWith (optionalCpuEngine errorCpu) damage post 0 ⟨nearCallData current (base+837),damage⟩
    rw [runsWith,if_pos rfl]
    exact ready
  have reached := text_error_cpu_block_world _ _ 11 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,resources,sameWorld⟩
  change pc=damage at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact text_damaged_initial_world owned current damage pending initial resources

/-- Every finite CPU/Linux prefix of either rejected native slice path is safe. -/
theorem text_slice_damage_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceDamageInputs retained owned data base pending) :
    ∀ steps, safePrefix textMachine (ErrorDamagedResult initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_slice_damage_world retained owned data base pending initial inputs)

/-- Either malformed native slice guard has an inhabited complete diagnostic result. -/
theorem text_slice_damage_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceDamageInputs retained owned data base pending) :
    ∃ final, ErrorDamagedResult initial pending final :=
  text_eventually_witness _ _ (text_slice_damage_world retained owned data base pending initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_slice_damage_world
#print axioms Mochi.Machine.Mread.text_slice_damage_safe
#print axioms Mochi.Machine.Mread.text_slice_damage_witness
