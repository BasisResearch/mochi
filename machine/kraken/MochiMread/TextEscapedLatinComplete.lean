import MochiMread.TextEscapedLatinInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem TextEscapedLatinHeap.oldText {spanOwned bodyOwned : BitVec 64 → Prop} {data : MachineData}
    {base stop : Int64} {size pointer counter : UInt64} {count offset length : Nat} {bytes pending : ByteArray}
    (heap : TextEscapedLatinHeap spanOwned bodyOwned data base stop size pointer counter count offset length bytes pending)
    (tables : Mochi.Disk.R2.Read.T)
    (logicalSpan : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (objectSize : tables.obj.size=size.toNat) (objectBytes : tables.obj.extract offset (offset+length)=bytes) :
    Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
      Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes) := by
  have logical := text_put_text_latin_spec tables data.regs.rdi.toNat offset length logicalSpan
    (by simpa only [objectSize] using heap.lengthBound)
    (by simpa only [objectSize] using heap.offsetBound)
  rw [objectBytes] at logical
  exact logical

/-- The original admitted escaped Latin entry, span callee, full streaming body and caller return refine the unchanged text action. -/
theorem text_escaped_latin_world (retained spanOwned bodyOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (size pointer counter : UInt64) (count offset length : Nat) (bytes pending : ByteArray) (initial : OutputWorld)
    (entry : TextEscapedEntryInputs retained data base)
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (retainedSubset : ∀ address, retained address → bodyOwned address)
    (heap : TextEscapedLatinHeap spanOwned bodyOwned data base stop size pointer counter count offset length bytes pending)
    (logicalSpan : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset (offset+length)=bytes) :
    Eventually textMachine (fun final => TextPackedLatinResult retained data base stop (pointer+UInt64.ofNat offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes))
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entered := text_escaped_encoding_world retained spanOwned errorOwned tables payload data base pending initial
    entry spanInputs countValid rowValid callSeparate textOwned
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,output⟩ ⟨actualOffset,actualLength,flag,position,sameWorld,logical,returned,
    offsetRegister,lengthRegister,offsetLimit,lengthLimit⟩
  have values := Except.ok.inj (congrArg Prod.fst (logical.symm.trans (logicalSpan (initial.stdout++pending))))
  have offsetEqual : actualOffset=offset := congrArg Prod.fst values
  have lengthEqual : actualLength=length := congrArg (fun span : Nat×Nat×Bool => span.2.1) values
  have flagEqual : flag=true := congrArg (fun span : Nat×Nat×Bool => span.2.2) values
  subst actualOffset
  subst actualLength
  subst flag
  change pc=base+62 at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have inputs := heap.toSpan returned lengthRegister
  have completed := text_latin_from_span_world bodyOwned current base stop size (UInt64.ofNat offset) pointer counter
    count bytes pending data.regs.rbx data.regs.rbp initial inputs
  have selected : ∀ address, retained address → spanOwned address :=
    fun address member => heap.bodySubset address (retainedSubset address member)
  have frame := returned.textCallerFrame selected entry.savesSeparate callSeparate
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  exact ⟨result.originalCaller retainedSubset frame,heap.oldText tables logicalSpan objectSize objectBytes⟩

theorem text_escaped_latin_safe (retained spanOwned bodyOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (size pointer counter : UInt64) (count offset length : Nat) (bytes pending : ByteArray) (initial : OutputWorld)
    (entry : TextEscapedEntryInputs retained data base)
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (retainedSubset : ∀ address, retained address → bodyOwned address)
    (heap : TextEscapedLatinHeap spanOwned bodyOwned data base stop size pointer counter count offset length bytes pending)
    (logicalSpan : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset (offset+length)=bytes) :
    ∀ steps, safePrefix textMachine (fun final => TextPackedLatinResult retained data base stop (pointer+UInt64.ofNat offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes)) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_latin_world retained spanOwned bodyOwned errorOwned tables payload data base stop size pointer counter count offset length
    bytes pending initial entry spanInputs countValid rowValid callSeparate textOwned retainedSubset heap logicalSpan
    objectSize objectBytes)

theorem text_escaped_latin_witness (retained spanOwned bodyOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (size pointer counter : UInt64) (count offset length : Nat) (bytes pending : ByteArray) (initial : OutputWorld)
    (entry : TextEscapedEntryInputs retained data base)
    (spanInputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (retainedSubset : ∀ address, retained address → bodyOwned address)
    (heap : TextEscapedLatinHeap spanOwned bodyOwned data base stop size pointer counter count offset length bytes pending)
    (logicalSpan : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset (offset+length)=bytes) :
    ∃ final, TextPackedLatinResult retained data base stop (pointer+UInt64.ofNat offset) bytes initial pending final ∧
      Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes) :=
  text_eventually_witness _ _ (text_escaped_latin_world retained spanOwned bodyOwned errorOwned tables payload data base stop size pointer counter count offset length
    bytes pending initial entry spanInputs countValid rowValid callSeparate textOwned retainedSubset heap logicalSpan
    objectSize objectBytes)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextEscapedLatinHeap.oldText
#print axioms Mochi.Machine.Mread.text_escaped_latin_world
#print axioms Mochi.Machine.Mread.text_escaped_latin_safe
#print axioms Mochi.Machine.Mread.text_escaped_latin_witness
