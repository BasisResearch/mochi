import MochiMread.TextSliceZeroHeapFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The complete admitted escaped raw empty call returns its original caller with every pending byte represented. -/
theorem text_escaped_raw_zero_world (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length : Nat)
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
    (retainedOwned : ∀ address, retained address → owned address)
    (heapOwned : ∀ address, owned address → spanOwned address)
    (sliceInputs : PutSliceZeroInputs owned (textEscapedRawData data base size pointer offset length)
      (base+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=size.toNat)
    (countOwned : ∀ index, index<8 →
      owned ((base+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned ((base+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textEscapedCallData data base).dmem
      (base+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textEscapedCallData data base).dmem
      (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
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
  have heap : ∀ address, owned address → current.dmem.get? address=
      (textEscapedRawData data base size pointer offset length).dmem.get? address := by
    intro address member
    rw [tail.1]
    exact returned.caller.memory address (heapOwned address member)
  have slots := text_escaped_raw_slice_slots returned tail rbxOwned rbpOwned
  have currentInputs := sliceInputs.heapFrame heap caller.registers.stack sizeRegister
    offsetRegister lengthRegister slots
  have currentSize : tables.obj.size=current.regs.rsi.toNat := by
    rw [sizeRegister]
    exact sizeEq
  have currentCount : Mem.loadInt current.dmem (base+Int64.ofInt (-1568)+2119776).toBitVec 8=
      some (pending.size : Int) := by
    rw [loadInt_frame _ 8 heap countOwned]
    exact countWord
  have currentPending : BytesAt current.dmem (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList := by
    apply bytesAt_frame heap _ pendingAt
    intro index inside
    apply bufferOwned index
    simpa only [Mochi.Impl.BA.length_toList] using inside
  have completed := text_slice_zero_buffered_world retained owned current (base+Int64.ofInt (-1568))
    stop counter tables.obj pending initial currentInputs currentSize retainedOwned countOwned bufferOwned
    currentCount currentPending pendingBound
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  apply text_raw_advised_result caller ?_ ?_ logical result
  · rw [offsetRegister,UInt64.toNat_ofNat',Nat.mod_eq_of_lt offsetBound]
  · rw [lengthRegister,UInt64.toNat_ofNat',Nat.mod_eq_of_lt lengthBound]

theorem text_escaped_raw_zero_safe (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length : Nat)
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
    (retainedOwned : ∀ address, retained address → owned address)
    (heapOwned : ∀ address, owned address → spanOwned address)
    (sliceInputs : PutSliceZeroInputs owned (textEscapedRawData data base size pointer offset length)
      (base+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=size.toNat)
    (countOwned : ∀ index, index<8 →
      owned ((base+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned ((base+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textEscapedCallData data base).dmem
      (base+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textEscapedCallData data base).dmem
      (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∀ steps, safePrefix textMachine
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables offset length initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_zero_world retained owned spanOwned errorOwned tables payload data base stop pending initial
    size pointer counter offset length entry spanInputs countValid rowValid callSeparate subset textOwned
    rbxOwned rbpOwned sizeOwned pointerOwned sizeWord pointerWord raw retainedOwned heapOwned sliceInputs
    sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

theorem text_escaped_raw_zero_witness (retained owned spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer counter : UInt64) (offset length : Nat)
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
    (retainedOwned : ∀ address, retained address → owned address)
    (heapOwned : ∀ address, owned address → spanOwned address)
    (sliceInputs : PutSliceZeroInputs owned (textEscapedRawData data base size pointer offset length)
      (base+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=size.toNat)
    (countOwned : ∀ index, index<8 →
      owned ((base+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned ((base+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textEscapedCallData data base).dmem
      (base+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textEscapedCallData data base).dmem
      (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∃ final : WorldState ProcessWorld,
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables offset length initial pending) final :=
  text_eventually_witness _ _ (text_escaped_raw_zero_world retained owned spanOwned errorOwned tables payload data base stop pending initial
    size pointer counter offset length entry spanInputs countValid rowValid callSeparate subset textOwned
    rbxOwned rbpOwned sizeOwned pointerOwned sizeWord pointerWord raw retainedOwned heapOwned sliceInputs
    sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_raw_zero_world
#print axioms Mochi.Machine.Mread.text_escaped_raw_zero_safe
#print axioms Mochi.Machine.Mread.text_escaped_raw_zero_witness
