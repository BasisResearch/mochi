import MochiMread.TextEscapedResume

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def TextEscapedEncodingResult (spanOwned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (data : MachineData) (base : Int64) (pending : ByteArray) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  ∃ offset length flag, final.cpu.pc=base+(if flag then 62 else 414) ∧ final.world=⟨initial,none⟩ ∧
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
      (Except.ok (offset,length,flag),initial.stdout++pending) ∧
    SpanReturn spanOwned (textEscapedCallData data base) offset length flag.toNat.toUInt64 final.cpu ∧
    final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.r9=UInt64.ofNat length ∧
    offset<2^64 ∧ length<2^64

/-- Every admitted escaped entry executes its native CALL, complete span callee, return loads and encoding branch. -/
theorem text_escaped_encoding_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index)) :
    Eventually textMachine (TextEscapedEncodingResult spanOwned tables data base pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entered := text_escaped_span_world retained spanOwned errorOwned tables payload data base pending initial
    entry inputs countValid rowValid
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,sameWorld,offset,length,flag,logical,returned⟩
  change pc=base+397 at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have bounds := text_escaped_span_word_bounds tables data.regs.rdi.toNat (initial.stdout++pending)
    offset length flag (text_escaped_bit_spec data.regs.rdi entry.escaped) countValid rowValid logical
  have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes :=
    bytesAt_frame returned.caller.memory textOwned (entry.callCode callSeparate)
  have dispatched := text_escaped_resume_world spanOwned data current base offset length flag ⟨initial,none⟩
    rfl returned currentCode bounds.1 bounds.2
  apply eventually_weaken textMachine _ _ _ ?_ dispatched
  rintro final ⟨position,returned,offsetRegister,lengthRegister,sameWorld⟩
  exact ⟨offset,length,flag,position,sameWorld,logical,returned,offsetRegister,lengthRegister,bounds⟩

theorem text_escaped_encoding_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index)) :
    ∀ steps, safePrefix textMachine (TextEscapedEncodingResult spanOwned tables data base pending initial) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_encoding_world retained spanOwned errorOwned tables payload data base
    pending initial entry inputs countValid rowValid callSeparate textOwned)

theorem text_escaped_encoding_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index)) :
    ∃ final, TextEscapedEncodingResult spanOwned tables data base pending initial final :=
  text_eventually_witness _ _ (text_escaped_encoding_world retained spanOwned errorOwned tables payload data base
    pending initial entry inputs countValid rowValid callSeparate textOwned)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_encoding_world
#print axioms Mochi.Machine.Mread.text_escaped_encoding_safe
#print axioms Mochi.Machine.Mread.text_escaped_encoding_witness
