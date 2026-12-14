import MochiMread.SpanErrorDamageCall
import MochiMread.SpanErrorWitness

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The damaged callee's stack depth with every original RAM byte retained. -/
def spanDamageProjection (data : MachineData) : MachineData :=
  {data with regs := {data.regs with rsp := data.regs.rsp-8}}

/-- Original size, stack and diagnostic resources for either short-table span guard. -/
structure SpanShortDamageInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerSpanBytes
  word : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int)
  short : size.toNat≤15
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  handler : DamagedInitialResources owned (spanDamageProjection data) (base+Int64.ofInt (-704)) pending
  handlerOwned : ∀ p, DamagedInitialRead owned (spanDamageProjection data) (base+Int64.ofInt (-704)) p → retained p
  disjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i

/-- Either real short-table size guard executes the actual damaged CALL and complete diagnostic exit. -/
theorem span_short_damage_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanShortDamageInputs retained owned data base size pending) :
    Eventually spanErrorMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let damage := base+Int64.ofInt (-704)
  let post := fun state : MachineState => DamagedInitialResources owned state.data damage pending
  obtain ⟨old,slot⟩ := inputs.slot
  have completed : runsWith (optionalCpuEngine spanErrorCpu) damage post 10 ⟨data,base⟩ := by
    apply span_error_short_exec _ span_error_scalar_executor data base damage size 1 post inputs.code
      inputs.word inputs.short (by
        intro offset member
        apply span_error_damage_outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)
    intro current memory vectors stack
    apply span_error_damage_call_exec _ span_error_scalar_executor current base damage old 0 post
      (by simpa only [memory] using inputs.code) (span_error_damage_outside base 184 (by decide))
      (by simpa only [memory,stack] using slot)
    have callFrame := nearCallData_memory retained current (base+189) (by
      simpa only [stack] using inputs.disjoint)
    have frame : ∀ p, DamagedInitialRead owned (spanDamageProjection data) damage p →
        (nearCallData current (base+189)).dmem.get? p=(spanDamageProjection data).dmem.get? p := by
      intro p member
      have selected := inputs.handlerOwned p member
      exact (callFrame p selected).trans (congrArg (fun mem => mem.get? p) memory)
    have calledStack : (nearCallData current (base+189)).regs.rsp=(spanDamageProjection data).regs.rsp := by
      simp only [nearCallData,eqCallData,spanDamageProjection,stack]
    have ready := DamagedInitialResources.stackFrame owned (spanDamageProjection data)
      (nearCallData current (base+189)) damage pending inputs.handler frame calledStack
    rw [runsWith,if_pos rfl]
    exact ready
  have reached := span_error_cpu_block_world _ _ 10 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans spanErrorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,resources,sameWorld⟩
  change pc=damage at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact span_error_eventually _ _ (damaged_initial_world owned current damage pending initial resources)

/-- Every finite native CPU/Linux prefix of either short span branch and its diagnostic is safe. -/
theorem span_short_damage_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanShortDamageInputs retained owned data base size pending) :
    ∀ steps, safePrefix spanErrorMachine (ErrorDamagedResult initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (span_short_damage_world retained owned data base size pending initial inputs)

/-- Either short span branch has an inhabited native diagnostic exit. -/
theorem span_short_damage_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanShortDamageInputs retained owned data base size pending) :
    ∃ final, ErrorDamagedResult initial pending final :=
  span_error_eventually_witness _ _ (span_short_damage_world retained owned data base size pending initial inputs)

/-- The mapped native short size selects the unchanged escaped-span error action. -/
theorem SpanShortDamageInputs.spec (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending output : ByteArray)
    (inputs : SpanShortDamageInputs retained owned data base size pending)
    (tables : Mochi.Disk.R2.Read.T) (tablePointer : UInt64)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115808).toBitVec) tablePointer tables.big)
    (escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1) :
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := by
  have address : (UInt64.ofBitVec (base+2115808).toBitVec).toBitVec+8#64=(base+2115816).toBitVec := by
    simp only [UInt64.toBitVec_ofBitVec,Int64.toBitVec_add,
      show (2115808 : Int64).toBitVec=2115808#64 by rfl,
      show (2115816 : Int64).toBitVec=2115816#64 by rfl,BitVec.add_assoc]
    rfl
  have word := mapped.sizeWord
  rw [address] at word
  have sizeInt := Option.some.inj (inputs.word.symm.trans word)
  have sizeEq : size.toNat=tables.big.size := by omega
  have small : tables.big.size≤15 := by have bounded := inputs.short; omega
  have zero : Mochi.Disk.rdU64 tables.big 8=0 := by
    simp only [Mochi.Disk.rdU64,show ¬8+8≤tables.big.size by omega,↓reduceIte]
  apply span_escape_row_error_spec tables data.regs.rdi.toNat output escaped
  · rw [zero]
    omega
  · rw [zero,Nat.zero_div]
    omega

/-- Both short native span branches and their complete diagnostic refine the old mapped span action. -/
theorem span_short_damage_refines_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanShortDamageInputs retained owned data base size pending)
    (tables : Mochi.Disk.R2.Read.T) (tablePointer : UInt64)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115808).toBitVec) tablePointer tables.big)
    (escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1) :
    Eventually spanErrorMachine (fun final =>
      (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
      ErrorDamagedResult initial pending final) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := span_short_damage_world retained owned data base size pending initial inputs
  apply eventually_weaken spanErrorMachine _ _ _ ?_ completed
  intro final result
  exact ⟨inputs.spec retained owned data base size pending (initial.stdout++pending) tables tablePointer mapped escaped,result⟩

end Mochi.Machine.Mread
