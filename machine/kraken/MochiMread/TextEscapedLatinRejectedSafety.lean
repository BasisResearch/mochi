import MochiMread.TextEscapedLatinRejected

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem text_escaped_latin_rejected_safe (retained spanOwned errorOwned owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (size : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data base pending)
    (sizeOwned : ∀ index, index<8 → spanOwned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113880).toBitVec 8=
      some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_latin_rejected_world retained spanOwned errorOwned owned tables payload data base
    size offset length pending initial entry inputs countValid rowValid callSeparate textOwned heap sizeOwned
    sizeWord objectSize decoded invalid)

theorem text_escaped_latin_rejected_witness (retained spanOwned errorOwned owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64) (data : MachineData) (base : Int64)
    (size : UInt64) (offset length : Nat) (pending : ByteArray) (initial : OutputWorld)
    (entry : TextEscapedEntryInputs retained data base)
    (inputs : SpanWorldInputs spanOwned errorOwned tables payload (textEscapedCallData data base)
      (base+Int64.ofInt (-1968)) (base+397) pending)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index))
    (heap : TextEscapedDamageHeap spanOwned owned data base pending)
    (sizeOwned : ∀ index, index<8 → spanOwned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt (textEscapedCallData data base).dmem (base+2113880).toBitVec 8=
      some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (decoded : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (offset,length,true),output))
    (invalid : size.toNat<length ∨ size.toNat-length<offset) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_escaped_latin_rejected_world retained spanOwned errorOwned owned tables payload data base
    size offset length pending initial entry inputs countValid rowValid callSeparate textOwned heap sizeOwned
    sizeWord objectSize decoded invalid)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_latin_rejected_safe
#print axioms Mochi.Machine.Mread.text_escaped_latin_rejected_witness
