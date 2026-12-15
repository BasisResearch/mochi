import MochiMread.AdviceLargeCanonical
import MochiMread.PutSliceSmallInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- Original fitting-buffer resources with either native counter-maintenance outcome. -/
structure PutSliceAdvisedFittingInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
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
  counterInitialBound : counter.toNat≤262143
  outside : ∀ offset : Nat, offset<837 → base+Int64.ofNat offset≠stop


/-- Earlier fitting-buffer inputs supply every resource for maintenance-capable execution. -/
theorem PutSliceAdvisedFittingInputs.of_bounded {retained owned data base stop bytes pending counter}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter where
  code := inputs.code
  codeOwned := inputs.codeOwned
  source := inputs.source
  sourceOwned := inputs.sourceOwned
  countOwned := inputs.countOwned
  prefixOwned := inputs.prefixOwned
  stackOwned := inputs.stackOwned
  retainedOwned := inputs.retainedOwned
  separate := inputs.separate
  bufferSeparate := inputs.bufferSeparate
  counterSeparate := inputs.counterSeparate
  counterDisjoint := inputs.counterDisjoint
  destinationDisjoint := inputs.destinationDisjoint
  countDisjoint := inputs.countDisjoint
  slots := inputs.slots
  returnWord := inputs.returnWord
  counterWord := inputs.counterWord
  countWord := inputs.countWord
  prefixBytes := inputs.prefixBytes
  bufferMapped := inputs.bufferMapped
  sizeEq := inputs.sizeEq
  lengthAdmitted := inputs.lengthAdmitted
  offsetAdmitted := inputs.offsetAdmitted
  nonempty := inputs.nonempty
  small := inputs.small
  pendingBound := inputs.pendingBound
  counterInitialBound := by have bounded := inputs.counterBound; omega
  outside := inputs.outside

/-- The preceding sum bound recovers the unchanged fitting-buffer predicate. -/
theorem PutSliceAdvisedFittingInputs.to_bounded {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (bounded : counter.toNat+data.regs.rcx.toNat≤262143) :
    PutSliceSmallInputs retained owned data base stop bytes pending counter where
  code := inputs.code
  codeOwned := inputs.codeOwned
  source := inputs.source
  sourceOwned := inputs.sourceOwned
  countOwned := inputs.countOwned
  prefixOwned := inputs.prefixOwned
  stackOwned := inputs.stackOwned
  retainedOwned := inputs.retainedOwned
  separate := inputs.separate
  bufferSeparate := inputs.bufferSeparate
  counterSeparate := inputs.counterSeparate
  counterDisjoint := inputs.counterDisjoint
  destinationDisjoint := inputs.destinationDisjoint
  countDisjoint := inputs.countDisjoint
  slots := inputs.slots
  returnWord := inputs.returnWord
  counterWord := inputs.counterWord
  countWord := inputs.countWord
  prefixBytes := inputs.prefixBytes
  bufferMapped := inputs.bufferMapped
  sizeEq := inputs.sizeEq
  lengthAdmitted := inputs.lengthAdmitted
  offsetAdmitted := inputs.offsetAdmitted
  nonempty := inputs.nonempty
  small := inputs.small
  pendingBound := inputs.pendingBound
  counterBound := bounded
  outside := inputs.outside

/-- Restricted to the original sum bound, the new predicate equals the unchanged fitting predicate. -/
theorem put_slice_advised_fitting_inputs_eq (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) :
    PutSliceSmallInputs retained owned data base stop bytes pending counter =
      (PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter ∧
        counter.toNat+data.regs.rcx.toNat≤262143) := by
  apply propext
  constructor
  · intro inputs
    exact ⟨PutSliceAdvisedFittingInputs.of_bounded inputs,inputs.counterBound⟩
  · rintro ⟨inputs,bounded⟩
    exact inputs.to_bounded bounded

/-- The original RAM bundle supplies all four PUSH separation premises for the enlarged physical region. -/
theorem PutSliceAdvisedFittingInputs.pre_separate {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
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
