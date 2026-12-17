import MochiMread.TextSpanFailureSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def TextEscapedDecodeResult (owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (data : MachineData) (base : Int64) (pending : ByteArray) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  TextEscapedSpanResult owned tables data base pending initial final ∨
  ((Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
    (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    ErrorDamagedResult initial pending final)

/-- The actual original escaped entry returns its decoded span or realizes the unchanged text error action. -/
theorem text_escaped_decode_narrow_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    Eventually textNarrowMachine (TextEscapedDecodeResult spanOwned tables data base pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := text_escaped_whole_span_narrow_world retained spanOwned errorOwned tables payload
    data base pending initial entry inputs
  apply eventually_weaken textNarrowMachine _ _ _ ?_ completed
  intro final result
  rcases result with returned | failed
  · exact Or.inl returned
  · exact Or.inr ⟨text_put_text_span_error_spec tables data.regs.rdi.toNat _ _ _ failed.1,failed.2⟩

theorem text_escaped_decode_narrow_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    ∀ steps, safePrefix textNarrowMachine (TextEscapedDecodeResult spanOwned tables data base pending initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_decode_narrow_world retained spanOwned errorOwned tables payload data base pending initial entry inputs)

theorem text_escaped_decode_narrow_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    ∃ final, TextEscapedDecodeResult spanOwned tables data base pending initial final :=
  text_narrow_eventually_witness _ _ (text_escaped_decode_narrow_world retained spanOwned errorOwned tables payload data base pending initial entry inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_decode_narrow_world
#print axioms Mochi.Machine.Mread.text_escaped_decode_narrow_safe
#print axioms Mochi.Machine.Mread.text_escaped_decode_narrow_witness
