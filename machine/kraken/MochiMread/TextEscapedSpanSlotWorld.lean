import MochiMread.TextSpanReturnTransport
import MochiMread.TextSpanSlotWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def TextEscapedSpanSlotResult (spanOwned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (data : MachineData) (base : Int64) (pending : ByteArray) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  final.cpu.pc=base+397 ∧ final.world=⟨initial,none⟩ ∧ ∃ offset length flag,
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
      (Except.ok (offset,length,flag),initial.stdout++pending) ∧
    SpanReturn spanOwned (textEscapedCallData data base) offset length flag.toNat.toUInt64 final.cpu ∧
    ∃ old, Mem.loadInt final.cpu.data.dmem
      ((textEscapedCallData data base).regs.rsp.toBitVec-8#64) 8=some old

/-- The original escaped entry and CALL compose with every admitted callee instruction and its old span action. -/
theorem text_escaped_span_slot_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    Eventually textMachine (TextEscapedSpanSlotResult spanOwned tables data base pending initial)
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
  have completed := text_span_valid_slot_world spanOwned errorOwned tables payload current
    (base+Int64.ofInt (-1968)) (base+397) pending initial (inputs.congr memory registers)
    countValid (by simpa only [argument] using rowValid)
  apply eventually_weaken textMachine _ _ _ ?_ completed
  rintro final ⟨position,sameWorld,offset,length,flag,logical,returned,slot⟩
  refine ⟨position,sameWorld,offset,length,flag,?_,returned.rebaseCaller memory registers vectors,?_⟩
  · simpa only [argument] using logical
  · simpa only [registers] using slot

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_span_slot_world
