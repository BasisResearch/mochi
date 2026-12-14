import MochiMread.ErrorRowsCompleteInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Every mapped table follows its complete native return or diagnostic path and the unchanged Lean rows action. -/
theorem rows_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : RowsWorldInputs retained owned data base stop bytes tablePointer pending) :
    Eventually errorMachine (RowsWorldResult data stop bytes pending initial base)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  by_cases valid : Mochi.Disk.rdU64 bytes 8≤if bytes.size<16 then 0 else (bytes.size-16)/8
  · obtain ⟨old,slot⟩ := inputs.slot
    have completed := reader_rows_refines_exec _ error_scalar_executor retained data base stop bytes
      (initial.stdout++pending) tablePointer old inputs.mapped inputs.code inputs.helperCode
      inputs.codeOwned inputs.helperOwned inputs.headerOwned inputs.stackOwned inputs.disjoint
      inputs.outside inputs.helperOutside inputs.positive valid slot inputs.returnWord
    have reached := error_cpu_block_world _ _ 16 _ ⟨initial,none⟩ rfl completed
    apply eventually_weaken errorMachine _ _ _ ?_ reached
    rintro final ⟨position,result,sameWorld⟩
    exact Or.inl ⟨position,sameWorld,result⟩
  · have badInputs := rows_world_bad_inputs retained owned data base stop bytes tablePointer pending inputs valid
    have completed := rows_damage_refines_world retained owned data base bytes.size.toUInt64 tablePointer
      (Mochi.Disk.rdU64 bytes 8).toUInt64 pending initial badInputs bytes inputs.mapped
    apply eventually_weaken errorMachine _ _ _ ?_ completed
    intro final result
    exact Or.inr result

/-- Every finite native CPU/Linux prefix of every mapped rows branch is safe. -/
theorem rows_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : RowsWorldInputs retained owned data base stop bytes tablePointer pending) :
    ∀ steps, safePrefix errorMachine (RowsWorldResult data stop bytes pending initial base) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (rows_complete_world retained owned data base stop bytes tablePointer pending initial inputs)

/-- Every mapped rows input has an inhabited native return or diagnostic result. -/
theorem rows_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : RowsWorldInputs retained owned data base stop bytes tablePointer pending) :
    ∃ final, RowsWorldResult data stop bytes pending initial base final :=
  error_eventually_witness _ _ (rows_complete_world retained owned data base stop bytes tablePointer pending initial inputs)

end Mochi.Machine.Mread
