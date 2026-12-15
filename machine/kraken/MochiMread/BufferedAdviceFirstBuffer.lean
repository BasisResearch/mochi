import MochiMread.BufferedAdviceFirstRam

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual first copy and count store represent the old pending bytes followed by exactly the selected prefix that fills the buffer. -/
theorem PutSliceAdvisedFirstFilled.buffer_bytes {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    BytesAt current.dmem (base+2119808).toBitVec
      (pending++(bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size)).toList := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  let piece := selected.extract 0 (65536-pending.size)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have pieceSize : piece.size=65536-pending.size := by
    simpa only [Nat.zero_add] using put_slice_extract_size selected 0 (65536-pending.size)
      (by rw [selectedSize]; omega) (Nat.zero_le _)
  have pieceList : piece.toList=selected.toList.take (65536-pending.size) := by
    simpa only [Nat.zero_add,List.drop_zero] using put_slice_extract_list selected 0 (65536-pending.size)
  have headBytes : BytesAt copied.dmem (base+2119808).toBitVec pending.toList :=
    put_slice_filling_prefix_frame owned data base pending before.dmem copied.dmem filled.frame
      (filled.start.pending_bytes inputs)
  have tailBytes : BytesAt copied.dmem
      ((base+2119808).toBitVec+BitVec.ofNat 64 pending.size) piece.toList := by
    apply put_slice_bytes_of_loads
    intro index bounded
    have inside : index<65536-pending.size := by
      simpa only [Mochi.Impl.BA.length_toList,pieceSize] using bounded
    have point := filled.selected index inside
    have pendingWord : before.regs.rdx=UInt64.ofNat pending.size := by rw [filled.start.registers]
    have byteEq : piece.toList[index]! = selected.toList[index]! := by
      rw [pieceList]
      simp only [List.getElem!_eq_getElem?_getD,List.getElem?_take_of_lt inside]
    simpa only [pendingWord,show (UInt64.ofNat pending.size).toBitVec=BitVec.ofNat 64 pending.size by rfl,
      byteEq,selected] using point
  have joined : BytesAt copied.dmem (base+2119808).toBitVec (pending.toList++piece.toList) := by
    apply put_slice_buffer_append _ _ _ _ headBytes
    simpa only [Mochi.Impl.BA.length_toList] using tailBytes
  have joinedBound : (pending.toList++piece.toList).length≤65536 := by
    simp only [List.length_append,Mochi.Impl.BA.length_toList,pieceSize]
    omega
  change BytesAt current.dmem (base+2119808).toBitVec (pending++piece).toList
  rw [filled.memory]
  have stored := put_slice_count_store_buffer copied.dmem base (65536#64).toInt
    (pending.toList++piece.toList) joinedBound joined
  simpa only [Mochi.Impl.BA.toList_append] using stored

/-- The actual first-copy state supplies the physical full payload and every existing Linux-model input to the inline flush. -/
theorem PutSliceAdvisedFirstFilled.inline_resources {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    PutSliceInlineResources current base
      (pending++(bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size)) := by
  refine ⟨filled.code inputs,filled.buffer_bytes inputs short overflow,?_,admission⟩
  apply put_slice_filled_payload_size pending _ short
  rw [put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted]
  exact overflow

end Mochi.Machine.Mread
