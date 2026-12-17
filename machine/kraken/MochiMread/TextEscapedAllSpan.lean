import MochiMread.TextSpanAllWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_escaped_whole_span_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    Eventually textMachine (TextEscapedWholeSpanResult spanOwned tables data base pending initial)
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
  have completed := text_span_complete_world spanOwned errorOwned tables payload current
    (base+Int64.ofInt (-1968)) (base+397) pending initial (inputs.congr memory registers)
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  rcases result with returned | failed
  · obtain ⟨position,sameWorld,offset,length,flag,logical,native⟩ := returned
    refine Or.inl ⟨position,sameWorld,offset,length,flag,?_,native.rebaseCaller memory registers vectors⟩
    simpa only [argument] using logical
  · obtain ⟨logical,native⟩ := failed
    exact Or.inr ⟨by simpa only [argument] using logical,native⟩

theorem text_escaped_whole_span_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    ∀ steps, safePrefix textMachine (TextEscapedWholeSpanResult spanOwned tables data base pending initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_whole_span_world retained spanOwned errorOwned tables payload data base pending initial entry inputs)

theorem text_escaped_whole_span_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending) :
    ∃ final, TextEscapedWholeSpanResult spanOwned tables data base pending initial final :=
  text_eventually_witness _ _ (text_escaped_whole_span_world retained spanOwned errorOwned tables payload data base pending initial entry inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_whole_span_world
#print axioms Mochi.Machine.Mread.text_escaped_whole_span_safe
#print axioms Mochi.Machine.Mread.text_escaped_whole_span_witness
