import MochiMread.PutSliceSmallSaved

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall

/-- Original physical bytes whose contents the four native PUSHs must retain. -/
def PutSlicePreOwned (owned : BitVec 64 → Prop) (base : Int64) (address : BitVec 64) : Prop :=
  owned address ∨
    (∃ index : Nat, index<65536 ∧ address=(base+2119808).toBitVec+BitVec.ofNat 64 index) ∨
    (∃ index : Nat, index<8 ∧ address=(base+2119552).toBitVec+BitVec.ofNat 64 index)

/-- Selected original bytes and all four actual saved words during the native copy loop. -/
def PutSliceLoopOwned (owned : BitVec 64 → Prop) (data : MachineData) (address : BitVec 64) : Prop :=
  owned address ∨ PutSliceSavedBytes data address

/-- Original RAM and old slice bounds for a positive slice that fits without a flush or mapping maintenance. -/
structure PutSliceSmallInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutSliceBytes
  codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  source : BytesAt data.dmem data.regs.rdi.toBitVec bytes.toList
  sourceOwned : ∀ index, index<bytes.size → owned (data.regs.rdi.toBitVec+BitVec.ofNat 64 index)
  countOwned : ∀ index, index<8 → owned ((base+2119776).toBitVec+BitVec.ofNat 64 index)
  prefixOwned : ∀ index, index<pending.size → owned ((base+2119808).toBitVec+BitVec.ofNat 64 index)
  stackOwned : ∀ index, index<8 → retained (data.regs.rsp.toBitVec+BitVec.ofNat 64 index)
  retainedOwned : ∀ address, retained address → owned address
  separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
    ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  bufferSeparate : ∀ bufferIndex, bufferIndex<65536 → ∀ offset : Nat, offset∈[8,16,24,32] →
    ∀ index, index<8 → (base+2119808).toBitVec+BitVec.ofNat 64 bufferIndex≠
      data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  counterSeparate : ∀ counterIndex, counterIndex<8 → ∀ offset : Nat, offset∈[8,16,24,32] →
    ∀ index, index<8 → (base+2119552).toBitVec+BitVec.ofNat 64 counterIndex≠
      data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  counterDisjoint : ∀ address, owned address → ∀ index, index<8 →
    address≠(base+2119552).toBitVec+BitVec.ofNat 64 index
  destinationDisjoint : ∀ address, owned address → ∀ index, index<data.regs.rcx.toNat →
    address≠(base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index)
  countDisjoint : ∀ address, retained address → ∀ index, index<8 →
    address≠(base+2119776).toBitVec+BitVec.ofNat 64 index
  slots : PutSliceStackWords data 4
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int)
  countWord : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some (pending.size : Int)
  prefixBytes : BytesAt data.dmem (base+2119808).toBitVec pending.toList
  bufferMapped : ∀ index, index<65536 → ∃ byte : UInt8,
    data.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index)=some byte
  sizeEq : bytes.size=data.regs.rsi.toNat
  lengthAdmitted : data.regs.rcx.toNat≤bytes.size
  offsetAdmitted : data.regs.rdx.toNat≤bytes.size-data.regs.rcx.toNat
  nonempty : 0<data.regs.rcx.toNat
  small : data.regs.rcx.toNat≤32767
  pendingBound : pending.size+data.regs.rcx.toNat≤65536
  counterBound : counter.toNat+data.regs.rcx.toNat≤262143
  outside : ∀ offset : Nat, offset<837 → base+Int64.ofNat offset≠stop

/-- The original RAM bundle supplies all four PUSH separation premises for the enlarged physical region. -/
theorem PutSliceSmallInputs.pre_separate {retained owned data base stop bytes pending counter}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSlicePreOwned owned base address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index := by
  intro address member offset listed index bounded
  rcases member with stable | buffer | counterByte
  · exact inputs.separate address stable offset listed index bounded
  · obtain ⟨bufferIndex,inside,position⟩ := buffer
    rw [position]
    exact inputs.bufferSeparate bufferIndex inside offset listed index bounded
  · obtain ⟨counterIndex,inside,position⟩ := counterByte
    rw [position]
    exact inputs.counterSeparate counterIndex inside offset listed index bounded

end Mochi.Machine.Mread
