import MochiMread.ErrorCountCompleteInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Every mapped table follows the complete native validation return or diagnostic path and the old rows guard. -/
theorem need_count_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : NeedCountWorldInputs retained owned data base stop bytes tablePointer pending) :
    Eventually errorMachine (NeedCountWorldResult data stop bytes pending initial base)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  by_cases valid : Mochi.Disk.rdU64 bytes 8≤if bytes.size<16 then 0 else (bytes.size-16)/8
  · obtain ⟨old,slot⟩ := inputs.slot
    have completed := need_count_refines_exec _ error_scalar_executor retained data base stop bytes
      (initial.stdout++pending) tablePointer old inputs.mapped inputs.code inputs.helperCode
      inputs.codeOwned inputs.helperOwned inputs.headerOwned inputs.stackOwned inputs.disjoint
      inputs.outside inputs.helperOutside valid slot inputs.returnWord
    have reached := error_cpu_block_world _ _ 13 _ ⟨initial,none⟩ rfl completed
    apply eventually_weaken errorMachine _ _ _ ?_ reached
    rintro final ⟨position,result,sameWorld⟩
    exact Or.inl ⟨position,sameWorld,result⟩
  · have badInputs := need_count_world_bad_inputs retained owned data base stop bytes tablePointer pending inputs valid
    have completed := need_count_damage_refines_world retained owned data base bytes.size.toUInt64 tablePointer
      (Mochi.Disk.rdU64 bytes 8).toUInt64 pending initial badInputs bytes inputs.mapped
    apply eventually_weaken errorMachine _ _ _ ?_ completed
    intro final result
    exact Or.inr result

/-- Every finite native CPU/Linux prefix of every mapped count-validation branch is safe. -/
theorem need_count_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : NeedCountWorldInputs retained owned data base stop bytes tablePointer pending) :
    ∀ steps, safePrefix errorMachine (NeedCountWorldResult data stop bytes pending initial base) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (need_count_complete_world retained owned data base stop bytes tablePointer pending initial inputs)

/-- Every mapped count-validation input has an inhabited native return or diagnostic result. -/
theorem need_count_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : NeedCountWorldInputs retained owned data base stop bytes tablePointer pending) :
    ∃ final, NeedCountWorldResult data stop bytes pending initial base final :=
  error_eventually_witness _ _ (need_count_complete_world retained owned data base stop bytes tablePointer pending initial inputs)

end Mochi.Machine.Mread
