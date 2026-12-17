import MochiMread.TextSpanLongRefines

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_span_complete_world (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending) :
    Eventually textMachine (SpanWorldResult retained tables data stop pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  by_cases short : tables.big.size≤15
  · have badInputs := span_world_short_inputs retained owned tables payload data base stop pending inputs short
    have completed := text_span_short_damage_refines_world retained owned data base tables.big.size.toUInt64
      pending initial badInputs tables payload inputs.mapped inputs.escaped
    apply eventually_weaken textMachine _ _ _ ?_ completed
    intro final result
    exact Or.inr result
  · have long : 16≤tables.big.size := by omega
    by_cases valid : Mochi.Disk.rdU64 tables.big 8≤(tables.big.size-16)/8 ∧
        data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2
    · obtain ⟨oldSlot,slot⟩ := inputs.slot
      obtain ⟨oldOffset,offsetWritable⟩ := inputs.offsetWritable
      obtain ⟨oldLength,lengthWritable⟩ := inputs.lengthWritable
      have completed := span_error_refines_exec retained tables (initial.stdout++pending) payload data base stop
        oldSlot oldOffset oldLength inputs.mapped inputs.code inputs.helper inputs.codeOwned inputs.helperOwned
        inputs.stackOwned inputs.structureOwned inputs.payloadOwned inputs.slotDisjoint inputs.offsetDisjoint
        inputs.lengthDisjoint inputs.outputDisjoint inputs.offsetSlotDisjoint inputs.lengthSlotDisjoint
        inputs.outside inputs.helperOutside offsetWritable lengthWritable slot inputs.returnWord inputs.escaped
        (by simpa only [show ¬tables.big.size<16 by omega,↓reduceIte] using valid.1) valid.2
      have reached := text_span_cpu_block_world _ _ 47 _ ⟨initial,none⟩ rfl completed
      apply eventually_weaken textMachine _ _ _ ?_ reached
      rintro final ⟨position,result,sameWorld⟩
      exact Or.inl ⟨position,sameWorld,result⟩
    · have badInputs := span_world_long_bad_inputs retained owned tables payload data base stop pending inputs long valid
      have completed := text_span_long_damage_refines_world retained owned data base tables.big.size.toUInt64 payload
        (Mochi.Disk.rdU64 tables.big 8).toUInt64 pending initial badInputs tables inputs.mapped inputs.escaped
      apply eventually_weaken textMachine _ _ _ ?_ completed
      intro final result
      exact Or.inr result

theorem text_span_complete_safe (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending) :
    ∀ steps, safePrefix textMachine (SpanWorldResult retained tables data stop pending initial) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_span_complete_world retained owned tables payload data base stop pending initial inputs)

theorem text_span_complete_witness (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending) :
    ∃ final, SpanWorldResult retained tables data stop pending initial final :=
  text_eventually_witness _ _
    (text_span_complete_world retained owned tables payload data base stop pending initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_span_complete_world
#print axioms Mochi.Machine.Mread.text_span_complete_safe
#print axioms Mochi.Machine.Mread.text_span_complete_witness
