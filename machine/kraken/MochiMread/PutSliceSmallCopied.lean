import MochiMread.PutSliceSmallPreparedBuffer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The copy loop retains its stable caller bytes, saved words and the freshly updated touched counter. -/
def PutSliceCopyOwned (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (address : BitVec 64) : Prop :=
  PutSliceLoopOwned owned data address ∨
    ∃ index : Nat, index<8 ∧ address=(base+2119552).toBitVec+BitVec.ofNat 64 index

/-- The exact intermediate copy and final store effects obtained from the native buffered body. -/
structure PutSliceSmallCopy (owned : BitVec 64 → Prop) (data entered : MachineData) (base : Int64)
    (bytes pending : ByteArray) (copied current : MachineData) : Prop where
  frame : ∀ address, PutSliceCopyOwned owned data base address →
    copied.dmem.get? address=entered.dmem.get? address
  copiedVectors : copied.zmms=entered.zmms
  registers : copied.regs={entered.regs with
    rax := entered.regs.r9,
    rcx := entered.regs.r9,
    rdx := UInt64.ofNat pending.size,
    rsi := copied.regs.rsi,
    rdi := UInt64.ofBitVec ((base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec),
    r10 := UInt64.ofBitVec (base+2119808).toBitVec}
  selected : ∀ index, index<entered.regs.r9.toNat → Mem.loadInt copied.dmem
    ((base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index) 1=
      some (((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList[index]!).toNat : Int)
  memory : current.dmem=Mem.storeInt copied.dmem (base+2119776).toBitVec 8
    (entered.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt
  vectors : current.zmms=entered.zmms
  finalRegisters : current.regs={copied.regs with rdx := entered.regs.r9+UInt64.ofNat pending.size,r9 := 0}

/-- The complete physical state needed to return and interpret an admitted buffered slice. -/
structure PutSliceSmallBuffered (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (current : MachineData) : Prop where
  memory : ∀ address, retained address → current.dmem.get? address=data.dmem.get? address
  saved : ∀ address, PutSliceSavedBytes data address →
    current.dmem.get? address=(putSlicePrologueData data).dmem.get? address
  frame : WordFrame {putSlicePrologueData data with dmem := current.dmem} current
  value : current.regs.rax=data.regs.rcx
  count : Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size+data.regs.rcx.toNat : Int)
  counterWord : Mem.loadInt current.dmem (base+2119552).toBitVec 8=some (counter.toNat+data.regs.rcx.toNat : Int)
  buffer : BytesAt current.dmem (base+2119808).toBitVec
    (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList

/-- The actual copy destination also avoids every updated touched-counter byte. -/
theorem PutSliceSmallEntered.copy_disjoint {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ address, PutSliceCopyOwned owned data base address → ∀ index, index<current.regs.r9.toNat →
      address≠(base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index := by
  intro address member index bounded
  rcases member with stable | counterByte
  · exact entered.destination_disjoint inputs address stable index bounded
  · obtain ⟨slot,small,position⟩ := counterByte
    have lengthWord : current.regs.r9=data.regs.rcx := by rw [entered.registers]
    rw [lengthWord] at bounded
    have fits := inputs.pendingBound
    have bufferPosition : (base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index=
        (base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index) := by
      change (base+2119808).toBitVec+BitVec.ofNat 64 pending.size+BitVec.ofNat 64 index=_
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    rw [position,bufferPosition]
    exact (put_slice_counter_buffer_disjoint base (pending.size+index) slot (by omega) small).symm

end Mochi.Machine.Mread
