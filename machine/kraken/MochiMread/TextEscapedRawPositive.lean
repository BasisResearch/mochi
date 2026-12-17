import MochiMread.TextAdviceReadResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Complete admitted escaped raw positive calls execute the native decoder, advice and output strategies through caller return. -/
theorem text_escaped_raw_positive_world (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (entry : TextEscapedEntryInputs retained data base)
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned ((base+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned (base+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceAdvisedBufferedInputs retained owned
        (textEscapedRawData data base size pointer offset length) (base+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textEscapedRawData data base size pointer offset length)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data base size pointer offset length)
      (base+Int64.ofInt (-1568)) tables.obj)
    (advice : TextAdviceReadResources spanOwned
      (Mem.storeInt (putSlicePrologueData (textEscapedRawData data base size pointer offset length)).dmem
        (base+2117984).toBitVec 8 (UInt64.ofNat length+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    Eventually textMachine
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables offset length initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entered := text_escaped_raw_prefix_world retained spanOwned errorOwned tables payload data base
    pending initial size pointer offset length entry spanInputs countValid rowValid callSeparate subset
    textOwned rbxOwned rbpOwned sizeOwned pointerOwned sizeWord pointerWord raw
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,sameWorld,caller,pointerRegister,sizeRegister,
    offsetRegister,lengthRegister,logical,offsetBound,lengthBound,encoded,returned,tail⟩
  change pc=base+Int64.ofInt (-1568) at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have heap := text_escaped_raw_heap_frame returned tail caller heapOwned
  have slots := text_escaped_raw_slice_slots returned tail rbxOwned rbpOwned
  have currentInputs : PutSliceAdvisedBufferedInputs retained owned current (base+Int64.ofInt (-1568))
      stop tables.obj pending counter ∨ PutSliceAdvisedLargeInputs retained owned current
      (base+Int64.ofInt (-1568)) stop tables.obj pending counter :=
    sliceInputs.elim (fun input => Or.inl (input.heapFrame heap.memory caller.registers.stack
      pointerRegister sizeRegister offsetRegister lengthRegister slots))
      (fun input => Or.inr (input.heapFrame heap.memory caller.registers.stack
        pointerRegister sizeRegister offsetRegister lengthRegister slots))
  have currentSeparate : PutSliceSourceCountSeparate current (base+Int64.ofInt (-1568)) tables.obj := by
    intro index inside slot small
    have original := separate index inside slot small
    change pointer.toBitVec+BitVec.ofNat 64 index≠
      (base+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 slot at original
    rw [pointerRegister]
    exact original
  have spanFrame := text_escaped_raw_heap_frame (owned := spanOwned) returned tail caller (fun _ member => member)
  have prologue := spanFrame.slicePrologue
  have changed := text_store_memory_frame spanOwned
    (putSlicePrologueData (textEscapedRawData data base size pointer offset length)).dmem
    (putSlicePrologueData current).dmem (base+2117984).toBitVec 8
    (UInt64.ofNat length+counter).toBitVec.toInt prologue.memory
  have maps := advice.frame changed
  have currentMaps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData current).dmem
        (base+Int64.ofInt (-1568)+2119552).toBitVec 8
        (current.regs.rcx+counter).toBitVec.toInt) (base+Int64.ofInt (-1568)) count := by
    rw [text_advice_counter_shift,lengthRegister]
    exact maps
  have completed := text_slice_positive_world retained owned current (base+Int64.ofInt (-1568)) stop
    tables.obj pending counter initial count currentInputs currentSeparate currentMaps admission
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  apply text_raw_advised_result caller ?_ ?_ logical result
  · rw [offsetRegister,UInt64.toNat_ofNat',Nat.mod_eq_of_lt offsetBound]
  · rw [lengthRegister,UInt64.toNat_ofNat',Nat.mod_eq_of_lt lengthBound]

theorem text_escaped_raw_positive_safe (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (entry : TextEscapedEntryInputs retained data base)
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned ((base+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned (base+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceAdvisedBufferedInputs retained owned
        (textEscapedRawData data base size pointer offset length) (base+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textEscapedRawData data base size pointer offset length)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data base size pointer offset length)
      (base+Int64.ofInt (-1568)) tables.obj)
    (advice : TextAdviceReadResources spanOwned
      (Mem.storeInt (putSlicePrologueData (textEscapedRawData data base size pointer offset length)).dmem
        (base+2117984).toBitVec 8 (UInt64.ofNat length+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables offset length initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_positive_world retained owned spanOwned errorOwned tables payload data base stop pending initial
    size pointer counter offset length count entry spanInputs countValid rowValid callSeparate subset
    textOwned rbxOwned rbpOwned sizeOwned pointerOwned sizeWord pointerWord raw heapOwned sliceInputs
    separate advice admission)

theorem text_escaped_raw_positive_witness (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length count : Nat)
    (entry : TextEscapedEntryInputs retained data base)
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (subset : ∀ address, retained address → spanOwned address)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → spanOwned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned ((base+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (raw : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (heapOwned : ∀ address, PutSlicePreOwned owned (base+Int64.ofInt (-1568)) address → spanOwned address)
    (sliceInputs : PutSliceAdvisedBufferedInputs retained owned
        (textEscapedRawData data base size pointer offset length) (base+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textEscapedRawData data base size pointer offset length)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textEscapedRawData data base size pointer offset length)
      (base+Int64.ofInt (-1568)) tables.obj)
    (advice : TextAdviceReadResources spanOwned
      (Mem.storeInt (putSlicePrologueData (textEscapedRawData data base size pointer offset length)).dmem
        (base+2117984).toBitVec 8 (UInt64.ofNat length+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ position : Nat,
      position∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofInt (-1568)+Int64.ofNat position⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld,
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables offset length initial pending) final :=
  text_eventually_witness _ _ (text_escaped_raw_positive_world retained owned spanOwned errorOwned tables payload data base stop pending initial
    size pointer counter offset length count entry spanInputs countValid rowValid callSeparate subset
    textOwned rbxOwned rbpOwned sizeOwned pointerOwned sizeWord pointerWord raw heapOwned sliceInputs
    separate advice admission)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_raw_positive_world
#print axioms Mochi.Machine.Mread.text_escaped_raw_positive_safe
#print axioms Mochi.Machine.Mread.text_escaped_raw_positive_witness
