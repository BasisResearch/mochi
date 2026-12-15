import MochiMread.PutSliceSmallPreparedSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Both native entry stores retain the original pending-count word. -/
theorem PutSliceSmallEntered.pending_count {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
  rw [loadInt_frame _ 8 (entered.original_frame inputs) inputs.countOwned]
  exact inputs.countWord

/-- Both native entry stores retain the represented pending output bytes. -/
theorem PutSliceSmallEntered.pending_bytes {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    BytesAt current.dmem (base+2119808).toBitVec pending.toList :=
  bytesAt_frame (entered.original_frame inputs)
    (by simpa only [Mochi.Impl.BA.length_toList] using inputs.prefixOwned) inputs.prefixBytes

/-- The copy destination is separated from every stable original byte and every native callee-save byte. -/
theorem PutSliceSmallEntered.destination_disjoint {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ address, PutSliceLoopOwned owned data address → ∀ index, index<current.regs.r9.toNat →
      address≠(base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index := by
  intro address member index bounded
  have lengthWord : current.regs.r9=data.regs.rcx := by rw [entered.registers]
  rw [lengthWord] at bounded
  have position : (base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index=
      (base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index) := by
    change (base+2119808).toBitVec+BitVec.ofNat 64 pending.size+BitVec.ofNat 64 index=_
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [position]
  rcases member with stable | saved
  · exact inputs.destinationDisjoint address stable index bounded
  · have fits := inputs.pendingBound
    exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address _ saved
      (Or.inr (Or.inl ⟨pending.size+index,by omega,rfl⟩))

/-- Original mapped buffer bytes supply every actual destination-byte store admission after the native entry. -/
theorem PutSliceSmallEntered.writable_destination {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ index, index<current.regs.r9.toNat → ∃ old : Int,
      Mem.loadInt current.dmem
        ((base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index) 1=some old := by
  intro index bounded
  have lengthWord : current.regs.r9=data.regs.rcx := by rw [entered.registers]
  rw [lengthWord] at bounded
  have fits := inputs.pendingBound
  have inside : pending.size+index<65536 := by omega
  obtain ⟨byte,loaded⟩ := inputs.bufferMapped (pending.size+index) inside
  have readable := (entered.buffer_frame inputs (pending.size+index) inside).trans loaded
  have position : (base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index=
      (base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index) := by
    change (base+2119808).toBitVec+BitVec.ofNat 64 pending.size+BitVec.ofNat 64 index=_
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  refine ⟨byte.toNat,?_⟩
  rw [position,Mem.loadInt_one,readable]
  rfl

end Mochi.Machine.Mread
