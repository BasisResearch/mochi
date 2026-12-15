import MochiMread.TextEscapedReturnResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Original physical text resources before the span callee writes its two scratch results. -/
structure TextEscapedLatinHeap (spanOwned bodyOwned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size pointer counter : UInt64) (count offset length : Nat)
    (bytes pending : ByteArray) : Prop where
  bodySubset : ∀ address, bodyOwned address → spanOwned address
  globals : TextLatinGlobals (textEscapedCallData data base).dmem base size pointer counter
    (UInt64.ofNat length) count
  stream : TextLatinStreamResources bodyOwned (textEscapedCallData data base) base
    (pointer+UInt64.ofNat offset) bytes
  sourceLength : bytes.size=length
  nonwrapping : (pointer+UInt64.ofNat offset).toNat+bytes.size<18446744073709551616
  counterSeparate : ∀ address, bodyOwned address → ∀ index, index<8 →
    address≠(base+2117984).toBitVec+BitVec.ofNat 64 index
  pendingAt : BytesAt (textEscapedCallData data base).dmem (base+2118240).toBitVec pending.toList
  countWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2118208).toBitVec 8=some (pending.size : Int)
  slots : TextLatinSlots (textEscapedCallData data base).dmem base
  bound : pending.size≤65536
  bufferOwned : ∀ index, index<65536 → spanOwned ((base+2118240).toBitVec+BitVec.ofNat 64 index)
  countWordOwned : ∀ index, index<8 → spanOwned ((base+2118208).toBitVec+BitVec.ofNat 64 index)
  sizeOwned : ∀ index, index<8 → spanOwned ((base+2113880).toBitVec+BitVec.ofNat 64 index)
  pointerOwned : ∀ index, index<8 → spanOwned ((base+2113872).toBitVec+BitVec.ofNat 64 index)
  counterOwned : ∀ index, index<8 → spanOwned ((base+2117984).toBitVec+BitVec.ofNat 64 index)
  adviceCountOwned : ∀ index, index<8 → spanOwned ((base+2117992).toBitVec+BitVec.ofNat 64 index)
  adviceTableOwned : ∀ entry, entry<count → ∀ index, index<8 →
    spanOwned ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64+BitVec.ofNat 64 index)
  adviceDescriptorOwned : ∀ entry, entry<count → ∀ descriptor : UInt64,
    Mem.loadInt (Mem.storeInt (textEscapedCallData data base).dmem (base+2117984).toBitVec 8
      (UInt64.ofNat length+counter).toBitVec.toInt)
      ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64) 8=some (descriptor.toNat : Int) →
    ∀ index, index<16 → spanOwned (descriptor.toBitVec+BitVec.ofNat 64 index)
  lengthBound : length≤size.toNat
  offsetBound : offset≤size.toNat-length
  stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
    bodyOwned (((textPrologueData data).regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index)
  originalReturnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  returnOutside : ∀ position : Nat, position∈[267,271,272,273] → base+Int64.ofNat position≠stop
  adviceAdmission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
    input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input

/-- The native span frame and actual decoded words establish every premise of the existing complete Latin-span theorem. -/
theorem TextEscapedLatinHeap.toSpan {spanOwned bodyOwned : BitVec 64 → Prop} {data current : MachineData}
    {base stop pc : Int64} {size pointer counter : UInt64} {count offset length : Nat} {bytes pending : ByteArray}
    (inputs : TextEscapedLatinHeap spanOwned bodyOwned data base stop size pointer counter count offset length bytes pending)
    (returned : SpanReturn spanOwned (textEscapedCallData data base) offset length 1 ⟨current,pc⟩)
    (lengthRegister : current.regs.r9=UInt64.ofNat length) :
    TextLatinSpanInputs bodyOwned current base stop size (UInt64.ofNat offset) pointer counter count bytes pending
      data.regs.rbx data.regs.rbp := by
  have bodyFrame := fun address member => returned.caller.memory address (inputs.bodySubset address member)
  have stream := inputs.stream.memoryFrame bodyFrame
  have globals := inputs.globals.frame returned.caller.memory inputs.sizeOwned inputs.pointerOwned inputs.counterOwned
    inputs.adviceCountOwned inputs.adviceTableOwned inputs.adviceDescriptorOwned
  have bufferFrame := fun index inside => returned.caller.memory _ (inputs.bufferOwned index inside)
  have pendingAt := text_latin_pending_memory_frame inputs.pendingAt inputs.bound bufferFrame
  have slots := inputs.slots.memoryFrame bufferFrame
  have countWord := (loadInt_frame (base+2118208).toBitVec 8 returned.caller.memory inputs.countWordOwned).trans inputs.countWord
  have lengthLimit : length<2^64 := by
    rw [←inputs.sourceLength]
    exact inputs.stream.sourceBound
  have sizeLimit : size.toNat<2^64 := by
    simpa only [UInt64.toNat_toBitVec] using size.toBitVec.isLt
  have offsetLimit : offset<2^64 := by have bound := inputs.offsetBound; omega
  have lengthValue : (UInt64.ofNat length).toNat=length := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt lengthLimit]
  have offsetValue : (UInt64.ofNat offset).toNat=offset := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt offsetLimit]
  have offsetWord : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some ((UInt64.ofNat offset).toNat : Int) := by
    simpa only [offsetValue] using returned.textOffsetWord
  have prefixInputs := globals.toPrefix stream.code offsetWord lengthRegister
    (by simpa only [lengthValue] using inputs.lengthBound)
    (by simpa only [offsetValue,lengthValue] using inputs.offsetBound) inputs.adviceAdmission
  have protectedStack : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index) := by
    intro position listed index inside
    exact inputs.bodySubset _ (inputs.stackOwned position listed index inside)
  refine ⟨prefixInputs,stream,?_,inputs.nonwrapping,inputs.counterSeparate,pendingAt,countWord,slots,inputs.bound,
    ?_,returned.textRbxWord ?_,returned.textRbpWord ?_,returned.textReturnWord ?_ inputs.originalReturnWord,inputs.returnOutside⟩
  · rw [lengthRegister,lengthValue]
    exact inputs.sourceLength
  · intro position listed index inside
    rw [text_escaped_span_stack data base current returned.caller.stack]
    exact inputs.stackOwned position listed index inside
  · simpa only [show UInt64.ofNat 16=(16 : UInt64) by rfl] using protectedStack 16 (by decide)
  · simpa only [show UInt64.ofNat 24=(24 : UInt64) by rfl] using protectedStack 24 (by decide)
  · simpa only [show UInt64.ofNat 32=(32 : UInt64) by rfl] using protectedStack 32 (by decide)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextEscapedLatinHeap.toSpan
