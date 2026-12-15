import MochiMread.TextSpanReturnTransport

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def TextEscapedSpanResult (spanOwned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (data : MachineData) (base : Int64) (pending : ByteArray) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  final.cpu.pc=base+397 ∧ final.world=⟨initial,none⟩ ∧ ∃ offset length flag,
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
      (Except.ok (offset,length,flag),initial.stdout++pending) ∧
    SpanReturn spanOwned (textEscapedCallData data base) offset length flag.toNat.toUInt64 final.cpu

/-- The original escaped entry and CALL compose with every admitted callee instruction and its old span action. -/
theorem text_escaped_span_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    Eventually textMachine (TextEscapedSpanResult spanOwned tables data base pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entered := text_escaped_prefix_world retained data base initial entry
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,ready,sameWorld⟩
  change pc=base+Int64.ofInt (-1968) at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have memory : current.dmem=(textEscapedCallData data base).dmem := ready.memory
  have registers : current.regs=(textEscapedCallData data base).regs := ready.registers
  have vectors : current.zmms=(textEscapedCallData data base).zmms := ready.vectors
  have argument : current.regs.rdi=data.regs.rdi := by
    rw [registers]
    rfl
  have completed := text_span_valid_world spanOwned errorOwned tables payload current
    (base+Int64.ofInt (-1968)) (base+397) pending initial (inputs.congr memory registers)
    countValid (by simpa only [argument] using rowValid)
  apply eventually_weaken textMachine _ _ _ ?_ completed
  rintro final ⟨position,sameWorld,offset,length,flag,logical,returned⟩
  refine ⟨position,sameWorld,offset,length,flag,?_,returned.rebaseCaller memory registers vectors⟩
  simpa only [argument] using logical

theorem text_escaped_span_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    ∀ steps, safePrefix textMachine (TextEscapedSpanResult spanOwned tables data base pending initial) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_span_world retained spanOwned errorOwned tables payload data base
    pending initial entry inputs countValid rowValid)

theorem text_escaped_span_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    ∃ final, TextEscapedSpanResult spanOwned tables data base pending initial final :=
  text_eventually_witness _ _ (text_escaped_span_world retained spanOwned errorOwned tables payload data base
    pending initial entry inputs countValid rowValid)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_span_world
#print axioms Mochi.Machine.Mread.text_escaped_span_safe
#print axioms Mochi.Machine.Mread.text_escaped_span_witness
