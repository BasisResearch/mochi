import MochiMread.TextNarrowWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Every escaped span branch and its complete diagnostic execute with the original Linux output contract. -/
theorem text_span_complete_narrow_world (retained owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending) :
    Eventually textNarrowMachine (SpanWorldResult retained tables data stop pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  text_span_output_eventually _ _ (span_complete_world retained owned tables payload data base stop pending initial inputs)

theorem text_span_complete_narrow_safe (retained owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending) :
    ∀ steps, safePrefix textNarrowMachine (SpanWorldResult retained tables data stop pending initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_span_complete_narrow_world retained owned tables payload data base stop pending initial inputs)

theorem text_span_complete_narrow_witness (retained owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending) :
    ∃ final, SpanWorldResult retained tables data stop pending initial final :=
  text_narrow_eventually_witness _ _ (text_span_complete_narrow_world retained owned tables payload data base stop pending initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_span_complete_narrow_world
#print axioms Mochi.Machine.Mread.text_span_complete_narrow_safe
#print axioms Mochi.Machine.Mread.text_span_complete_narrow_witness
