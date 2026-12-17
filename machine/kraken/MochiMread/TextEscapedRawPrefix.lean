import MochiMread.TextRawTransferWorld
import MochiMread.TextEscapedReturnResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The admitted escaped raw entry reaches the native slice tail call with the original caller restored. -/
theorem text_escaped_raw_prefix_world (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer : UInt64) (offset length : Nat)
    (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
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
      (Except.ok (offset,length,false),output)) :
    Eventually textMachine (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
      final.world=⟨initial,none⟩ ∧ StringFrame retained data final.cpu.data ∧
      final.cpu.data.regs.rdi=pointer ∧ final.cpu.data.regs.rsi=size ∧
      final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.rcx=UInt64.ofNat length ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.putSlice tables.obj offset length) ∧
      offset<2^64 ∧ length<2^64 ∧
      ∃ encoded : MachineData,
        SpanReturn spanOwned (textEscapedCallData data base) offset length 0 ⟨encoded,base+414⟩ ∧
        TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final.cpu)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have decoded := text_escaped_encoding_world retained spanOwned errorOwned tables payload data base
    pending initial entry inputs countValid rowValid callSeparate textOwned
  apply eventually_trans textMachine _ _ _ decoded
  rintro ⟨⟨current,pc⟩,world⟩ ⟨actualOffset,actualLength,flag,position,sameWorld,
    logical,returned,offsetRegister,lengthRegister,offsetBound,lengthBound⟩
  have same : (actualOffset,actualLength,flag)=(offset,length,false) := by
    have equality := logical.symm.trans (raw (initial.stdout++pending))
    exact Except.ok.inj (Prod.mk.inj equality).1
  cases same
  rw [if_neg (by decide : ¬false=true)] at position
  change pc=base+414 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have code : BytesAt current.dmem base.toBitVec readerPutTextBytes :=
    bytesAt_frame returned.caller.memory textOwned (entry.callCode callSeparate)
  have currentSize : Mem.loadInt current.dmem (base+2113880).toBitVec 8=some (size.toNat : Int) := by
    rw [loadInt_frame _ 8 returned.caller.memory sizeOwned]
    exact sizeWord
  have currentPointer : Mem.loadInt current.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int) := by
    rw [loadInt_frame _ 8 returned.caller.memory pointerOwned]
    exact pointerWord
  have bodyFrame := returned.textCallerFrame subset entry.savesSeparate callSeparate
  have transferred := text_raw_transfer_world current base size pointer data.regs.rbx data.regs.rbp initial
    code currentSize currentPointer (returned.textRbxWord rbxOwned) (returned.textRbpWord rbpOwned)
  apply eventually_weaken textMachine _ _ _ ?_ transferred
  rintro final ⟨position,ready,sameWorld⟩
  obtain ⟨memory,vectors,registers⟩ := ready
  have frame : StringFrame retained data final.cpu.data := by
    refine ⟨⟨rfl,vectors.trans bodyFrame.registers.vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · change final.cpu.data.regs.rsp=data.regs.rsp
      rw [registers]
      change current.regs.rsp+16+8+8=data.regs.rsp
      rw [bodyFrame.registers.stack]
      change (data.regs.rsp-8-8-16)+16+8+8=data.regs.rsp
      simp only [UInt64.sub_add_cancel]
    · exact congrArg (fun regs => regs.rbx) registers
    · exact congrArg (fun regs => regs.rbp) registers
    · exact (congrArg (fun regs => regs.r12) registers).trans bodyFrame.registers.r12
    · exact (congrArg (fun regs => regs.r13) registers).trans bodyFrame.registers.r13
    · exact (congrArg (fun regs => regs.r14) registers).trans bodyFrame.registers.r14
    · exact (congrArg (fun regs => regs.r15) registers).trans bodyFrame.registers.r15
    · intro address member
      rw [memory]
      exact bodyFrame.memory address member
  refine ⟨position,sameWorld,frame,?_,?_,?_,?_,text_put_text_raw_spec tables data.regs.rdi.toNat
    offset length raw,offsetBound,lengthBound,current,returned,?_,?_,?_⟩
  · exact congrArg (fun regs => regs.rdi) registers
  · exact congrArg (fun regs => regs.rsi) registers
  · exact (congrArg (fun regs => regs.rdx) registers).trans offsetRegister
  · exact (congrArg (fun regs => regs.rcx) registers).trans lengthRegister
  · exact memory
  · exact vectors
  · exact registers

theorem text_escaped_raw_prefix_safe (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer : UInt64) (offset length : Nat)
    (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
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
      (Except.ok (offset,length,false),output)) :
    ∀ steps, safePrefix textMachine (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
      final.world=⟨initial,none⟩ ∧ StringFrame retained data final.cpu.data ∧
      final.cpu.data.regs.rdi=pointer ∧ final.cpu.data.regs.rsi=size ∧
      final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.rcx=UInt64.ofNat length ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.putSlice tables.obj offset length) ∧
      offset<2^64 ∧ length<2^64 ∧
      ∃ encoded : MachineData,
        SpanReturn spanOwned (textEscapedCallData data base) offset length 0 ⟨encoded,base+414⟩ ∧
        TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final.cpu) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_raw_prefix_world retained spanOwned errorOwned tables payload data base pending initial size pointer offset length
    entry inputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw)

theorem text_escaped_raw_prefix_witness (retained spanOwned errorOwned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (pending : ByteArray) (initial : OutputWorld) (size pointer : UInt64) (offset length : Nat)
    (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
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
      (Except.ok (offset,length,false),output)) :
    ∃ final : WorldState ProcessWorld, (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
      final.world=⟨initial,none⟩ ∧ StringFrame retained data final.cpu.data ∧
      final.cpu.data.regs.rdi=pointer ∧ final.cpu.data.regs.rsi=size ∧
      final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.rcx=UInt64.ofNat length ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.putSlice tables.obj offset length) ∧
      offset<2^64 ∧ length<2^64 ∧
      ∃ encoded : MachineData,
        SpanReturn spanOwned (textEscapedCallData data base) offset length 0 ⟨encoded,base+414⟩ ∧
        TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final.cpu) final :=
  text_eventually_witness _ _ (text_escaped_raw_prefix_world retained spanOwned errorOwned tables payload data base pending initial size pointer offset length
    entry inputs countValid rowValid callSeparate subset textOwned rbxOwned rbpOwned sizeOwned pointerOwned
    sizeWord pointerWord raw)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_raw_prefix_world
#print axioms Mochi.Machine.Mread.text_escaped_raw_prefix_safe
#print axioms Mochi.Machine.Mread.text_escaped_raw_prefix_witness
