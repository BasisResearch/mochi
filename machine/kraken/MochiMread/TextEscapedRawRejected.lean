import MochiMread.TextRawDamageHandler
import MochiMread.TextPackedRawRejectedSafety

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The original escaped raw entry derives five writable slice slots and executes either rejected source guard through the full native diagnostic. -/
theorem text_escaped_raw_rejected_world (retained spanOwned errorOwned sliceRetained owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (size pointer : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (rbxOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      spanOwned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data base pending)
    (sliceCode : BytesAt (textEscapedCallData data base).dmem
      (base+Int64.ofInt (-1568)).toBitVec readerPutSliceBytes)
    (sliceSpanOwned : ∀ index, index<readerPutSliceBytes.length →
      spanOwned ((base+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (sliceCodeOwned : ∀ index, index<readerPutSliceBytes.length →
      sliceRetained ((base+Int64.ofInt (-1568)).toBitVec+BitVec.ofNat 64 index))
    (handlerOwned : ∀ address, DamagedInitialRead owned (putSliceDamageProjection data)
      ((base+Int64.ofInt (-1568))-1104) address → sliceRetained address)
    (separate : ∀ address, sliceRetained address → ∀ position : Nat, position∈[8,16,24,32,40] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (sizeOwned : ∀ index, index<8 → spanOwned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → spanOwned ((base+2113872).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113880).toBitVec 8=
      some (size.toNat : Int))
    (pointerWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113872).toBitVec 8=
      some (pointer.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,false),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entered := text_escaped_encoding_slot_world retained spanOwned errorOwned tables payload data base
    pending initial entry inputs countValid rowValid callSeparate textOwned
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨encoded,pc⟩,world⟩ ⟨actualOffset,actualLength,flag,position,sameWorld,logical,returned,
    offsetRegister,lengthRegister,offsetBound,lengthBound,helperSlot⟩
  have same : (actualOffset,actualLength,flag)=(offset,length,false) :=
    Except.ok.inj (congrArg Prod.fst (logical.symm.trans (decoded (initial.stdout++pending))))
  cases same
  change pc=base+414 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have code : BytesAt encoded.dmem base.toBitVec readerPutTextBytes :=
    bytesAt_frame returned.caller.memory textOwned (entry.callCode callSeparate)
  have currentSize : Mem.loadInt encoded.dmem (base+2113880).toBitVec 8=some (size.toNat : Int) := by
    rw [loadInt_frame _ 8 returned.caller.memory sizeOwned]
    exact sizeWord
  have currentPointer : Mem.loadInt encoded.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int) := by
    rw [loadInt_frame _ 8 returned.caller.memory pointerOwned]
    exact pointerWord
  have damage := heap.toDamage returned helperSlot textOwned
  have transferred := text_raw_transfer_world encoded base size pointer data.regs.rbx data.regs.rbp initial
    code currentSize currentPointer (returned.textRbxWord rbxOwned) (returned.textRbpWord rbpOwned)
  apply eventually_trans textMachine _ _ _ transferred
  rintro ⟨⟨current,next⟩,output⟩ ⟨position,tail,sameWorld⟩
  change next=base+Int64.ofInt (-1568) at position
  subst next
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have stack := text_raw_tail_original_stack returned tail
  have projectedStack : (putSliceDamageProjection current).regs.rsp=(putSliceDamageProjection data).regs.rsp := by
    simp only [putSliceDamageProjection,stack]
  have offsetValue : (UInt64.ofNat offset).toNat=offset := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt offsetBound]
  have lengthValue : (UInt64.ofNat length).toNat=length := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt lengthBound]
  have finalSize : current.regs.rsi=size := by rw [tail.2.2]
  have finalOffset : current.regs.rdx.toNat=offset := by
    rw [tail.2.2,offsetRegister]
    exact offsetValue
  have finalLength : current.regs.rcx.toNat=length := by
    rw [tail.2.2,lengthRegister]
    exact lengthValue
  have fiveSlots : PutSliceStackWords current 5 := by
    exact @text_escaped_raw_damage_slots spanOwned data encoded base (base+414) offset length size pointer
      ⟨current,base+Int64.ofInt (-1568)⟩ returned tail rbxOwned rbpOwned inputs.stackOwned
  have handler : DamagedInitialResources owned (putSliceDamageProjection current)
      ((base+Int64.ofInt (-1568))-1104) pending :=
    text_raw_tail_damage_handler tail damage.handler
  have physical : PutSliceDamageInputs sliceRetained owned current (base+Int64.ofInt (-1568)) pending := by
    refine ⟨?_,sliceCodeOwned,fiveSlots,?_,handler,?_,?_⟩
    · rw [tail.1]
      exact bytesAt_frame returned.caller.memory sliceSpanOwned sliceCode
    · rw [finalSize,finalLength,finalOffset]
      exact invalid
    · intro address member
      exact handlerOwned address ((damaged_initial_read_stack projectedStack).mp member)
    · simpa only [stack] using separate
  have completed := text_slice_damage_world sliceRetained owned current (base+Int64.ofInt (-1568))
    pending initial physical
  have nativeSize : tables.obj.size=current.regs.rsi.toNat := by rw [finalSize]; exact objectSize
  have oldSlice := physical.spec sliceRetained owned current (base+Int64.ofInt (-1568)) pending
    (initial.stdout++pending) tables.obj nativeSize
  have oldText := text_put_text_raw_spec tables data.regs.rdi.toNat offset length decoded
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  refine ⟨result,?_⟩
  rw [oldText]
  simpa only [finalOffset,finalLength] using oldSlice

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_raw_rejected_world
