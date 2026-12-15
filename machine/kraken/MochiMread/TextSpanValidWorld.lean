import MochiMread.TextEscapedEntryWorld
import MochiMread.SpanErrorWholeWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The complete admitted escaped-span callee runs its47 native instructions in the text process model. -/
theorem text_span_valid_world (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    Eventually textMachine
      (fun final => final.cpu.pc=stop ∧ final.world=⟨initial,none⟩ ∧
        ∃ offset length flag,
          (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
            (Except.ok (offset,length,flag),initial.stdout++pending) ∧
          SpanReturn retained data offset length flag.toNat.toUInt64 final.cpu)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨oldSlot,slot⟩ := inputs.slot
  obtain ⟨oldOffset,offsetWritable⟩ := inputs.offsetWritable
  obtain ⟨oldLength,lengthWritable⟩ := inputs.lengthWritable
  have completed := span_error_refines_exec retained tables (initial.stdout++pending) payload data base stop
    oldSlot oldOffset oldLength inputs.mapped inputs.code inputs.helper inputs.codeOwned inputs.helperOwned
    inputs.stackOwned inputs.structureOwned inputs.payloadOwned inputs.slotDisjoint inputs.offsetDisjoint
    inputs.lengthDisjoint inputs.outputDisjoint inputs.offsetSlotDisjoint inputs.lengthSlotDisjoint
    inputs.outside inputs.helperOutside offsetWritable lengthWritable slot inputs.returnWord inputs.escaped
    countValid rowValid
  have reached := text_cpu_block_world stop _ 47 ⟨data,base⟩ ⟨initial,none⟩ rfl
    (text_span_cpu_runs stop _ 47 ⟨data,base⟩ completed)
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,result,sameWorld⟩
  exact ⟨position,sameWorld,result⟩

theorem text_span_valid_safe (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    ∀ steps, safePrefix textMachine
      (fun final => final.cpu.pc=stop ∧ final.world=⟨initial,none⟩ ∧
        ∃ offset length flag,
          (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
            (Except.ok (offset,length,flag),initial.stdout++pending) ∧
          SpanReturn retained data offset length flag.toNat.toUInt64 final.cpu) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_span_valid_world retained owned tables payload data base stop pending initial
    inputs countValid rowValid)

theorem text_span_valid_witness (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=stop ∧ final.world=⟨initial,none⟩ ∧
      ∃ offset length flag,
        (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
          (Except.ok (offset,length,flag),initial.stdout++pending) ∧
        SpanReturn retained data offset length flag.toNat.toUInt64 final.cpu :=
  text_eventually_witness _ _ (text_span_valid_world retained owned tables payload data base stop pending initial
    inputs countValid rowValid)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_span_valid_world
#print axioms Mochi.Machine.Mread.text_span_valid_safe
#print axioms Mochi.Machine.Mread.text_span_valid_witness
