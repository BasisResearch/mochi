import MochiMread.TextEscapedAllSpan

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_escaped_decode_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    Eventually textMachine (TextEscapedDecodeResult spanOwned tables data base pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := text_escaped_whole_span_world retained spanOwned errorOwned tables payload
    data base pending initial entry inputs
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  rcases result with returned | failed
  · exact Or.inl returned
  · exact Or.inr ⟨text_put_text_span_error_spec tables data.regs.rdi.toNat _ _ _ failed.1,failed.2⟩

theorem text_escaped_decode_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    ∀ steps, safePrefix textMachine (TextEscapedDecodeResult spanOwned tables data base pending initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_decode_world retained spanOwned errorOwned tables payload data base pending initial entry inputs)

theorem text_escaped_decode_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    ∃ final, TextEscapedDecodeResult spanOwned tables data base pending initial final :=
  text_eventually_witness _ _ (text_escaped_decode_world retained spanOwned errorOwned tables payload data base pending initial entry inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_decode_world
#print axioms Mochi.Machine.Mread.text_escaped_decode_safe
#print axioms Mochi.Machine.Mread.text_escaped_decode_witness
