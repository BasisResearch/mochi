import MochiMread.PutSliceSmallCopiedWords

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual native byte stores and count store represent the exact old pending output followed by the selected slice. -/
theorem PutSliceSmallCopy.buffer_bytes {retained owned data base stop bytes pending counter enteredData copied current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    BytesAt current.dmem (base+2119808).toBitVec
      (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat inputs.lengthAdmitted inputs.offsetAdmitted
  have lengthWord : enteredData.regs.r9=data.regs.rcx := by rw [entered.registers]
  have selectedBytes : BytesAt copied.dmem
      ((base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec) selected.toList := by
    apply put_slice_bytes_of_loads
    intro index bounded
    apply copy.selected index
    simpa only [lengthWord,Mochi.Impl.BA.length_toList,selectedSize] using bounded
  have prefixFrame : ∀ address, owned address → copied.dmem.get? address=enteredData.dmem.get? address :=
    fun address member => copy.frame address (Or.inl (Or.inl member))
  have prefixBytes : BytesAt copied.dmem (base+2119808).toBitVec pending.toList :=
    bytesAt_frame prefixFrame
      (by simpa only [Mochi.Impl.BA.length_toList] using inputs.prefixOwned) (entered.pending_bytes inputs)
  have joined : BytesAt copied.dmem (base+2119808).toBitVec (pending.toList++selected.toList) := by
    apply put_slice_buffer_append copied.dmem (base+2119808).toBitVec pending.toList selected.toList prefixBytes
    simpa only [Mochi.Impl.BA.length_toList,
      show (UInt64.ofNat pending.size).toBitVec=BitVec.ofNat 64 pending.size by rfl] using selectedBytes
  have joinedBound : (pending.toList++selected.toList).length≤65536 := by
    simp only [List.length_append,Mochi.Impl.BA.length_toList,selectedSize]
    exact inputs.pendingBound
  rw [copy.memory]
  have stored := put_slice_count_store_buffer copied.dmem base
    (enteredData.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt (pending.toList++selected.toList) joinedBound joined
  simpa only [Mochi.Impl.BA.toList_append,selected] using stored

/-- The original resource bundle derives every final physical invariant needed by the actual native epilogue. -/
theorem PutSliceSmallCopy.buffered {retained owned data base stop bytes pending counter enteredData copied current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    PutSliceSmallBuffered retained data base bytes pending counter current :=
  ⟨copy.original_frame inputs entered,copy.saved_frame inputs entered,copy.caller_frame entered,
    copy.return_value entered,copy.pending_count inputs entered,copy.counter_word inputs entered,
    copy.buffer_bytes inputs entered⟩

end Mochi.Machine.Mread
