import MochiMread.PutSliceBufferedFirstBuffer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Mapped source bytes avoid the pending-count word stored between the two actual copies. -/
def PutSliceSourceCountSeparate (data : MachineData) (base : Int64) (bytes : ByteArray) : Prop :=
  ∀ index, index<bytes.size → ∀ slot, slot<8 →
    data.regs.rdi.toBitVec+BitVec.ofNat 64 index≠(base+2119776).toBitVec+BitVec.ofNat 64 slot

/-- The old source bounds carry mapped-source separation to the actual shifted source pointer. -/
theorem PutSlicePartialStart.source_count_disjoint {retained owned data entered before base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSlicePartialStart data entered before base counter pending)
    (separate : PutSliceSourceCountSeparate data base bytes) :
    ∀ index, index<before.regs.r9.toNat → ∀ slot, slot<8 →
      before.regs.r8.toBitVec+BitVec.ofNat 64 index≠(base+2119776).toBitVec+BitVec.ofNat 64 slot := by
  have pointer : before.regs.r8=data.regs.rdi+data.regs.rdx := by rw [start.registers,start.entered.registers]
  have length : before.regs.r9=data.regs.rcx := by rw [start.registers,start.entered.registers]
  have offsetBits : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  intro index bounded slot inside
  have admittedLength := inputs.lengthAdmitted
  have admittedOffset := inputs.offsetAdmitted
  have sourceBound : data.regs.rdx.toNat+index<bytes.size := by rw [length] at bounded; omega
  have disjoint := separate (data.regs.rdx.toNat+index) sourceBound slot inside
  simpa only [pointer,UInt64.toBitVec_add,offsetBits,BitVec.ofNat_add,BitVec.add_assoc] using disjoint

/-- The first native byte loop and pending-count store retain every old selected source byte under the explicit mapping separation. -/
theorem PutSliceFirstFilled.source_bytes {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending)
    (separate : PutSliceSourceCountSeparate data base bytes) :
    BytesAt current.dmem before.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have length : before.regs.r9=data.regs.rcx := by rw [filled.start.registers,filled.start.entered.registers]
  have copiedRead : BytesAt copied.dmem before.regs.r8.toBitVec selected.toList := by
    apply bytesAt_frame filled.frame _ (filled.start.source_bytes inputs)
    intro index bounded
    exact Or.inl (Or.inl (Or.inl (filled.start.source_owned inputs index
      (by
        change index<selected.toList.length at bounded
        simpa only [length,Mochi.Impl.BA.length_toList,selectedSize] using bounded))))
  intro index bounded
  rw [filled.memory]
  exact (Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec
    (before.regs.r8.toBitVec+BitVec.ofNat 64 index) 8 (65536#64).toInt
    (filled.start.source_count_disjoint inputs separate index
      (by
        change index<selected.toList.length at bounded
        simpa only [length,Mochi.Impl.BA.length_toList,selectedSize] using bounded))).trans
    (copiedRead index bounded)

/-- The actual source advance points to exactly the old selected uncopied suffix. -/
theorem PutSliceFirstFilled.remaining_source_bytes {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    BytesAt current.dmem current.regs.r8.toBitVec
      ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
        (65536-pending.size)
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size).toList := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  let cut := 65536-pending.size
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have cutBound : cut≤selected.size := by rw [selectedSize]; exact Nat.le_of_lt overflow
  have fragment := put_slice_source_bytes current.dmem before.regs.r8.toBitVec selected cut (selected.size-cut)
    (filled.source_bytes inputs separate) (Nat.sub_le _ _) (by omega)
  have endpoint : cut+(selected.size-cut)=selected.size := by omega
  rw [endpoint] at fragment
  have pointer : current.regs.r8.toBitVec=before.regs.r8.toBitVec+BitVec.ofNat 64 cut := by
    rw [filled.finalRegisters,UInt64.toBitVec_add]
    change BitVec.ofNat 64 cut+before.regs.r8.toBitVec=before.regs.r8.toBitVec+BitVec.ofNat 64 cut
    exact BitVec.add_comm _ _
  simpa only [pointer] using fragment

/-- The represented suffix has exactly the positive native remaining count. -/
theorem PutSliceFirstFilled.remaining_size {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
      (65536-pending.size)
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size).size=
        current.regs.r9.toNat := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  let cut := 65536-pending.size
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have cutBound : cut≤selected.size := by rw [selectedSize]; exact Nat.le_of_lt overflow
  have endpoint : cut+(selected.size-cut)=selected.size := by omega
  have size := put_slice_extract_size selected cut (selected.size-cut) (Nat.sub_le _ _) (by omega)
  rw [endpoint] at size
  apply size.trans
  rw [selectedSize]
  exact (filled.remaining_length inputs short overflow).1.symm

/-- The shifted suffix retains ownership of its original mapped source bytes. -/
theorem PutSliceFirstFilled.remaining_source_owned {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    ∀ index, index<current.regs.r9.toNat → owned (current.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
  intro index bounded
  have remaining := (filled.remaining_length inputs short overflow).1
  have length : before.regs.r9=data.regs.rcx := by rw [filled.start.registers,filled.start.entered.registers]
  have member := filled.start.source_owned inputs ((65536-pending.size)+index) (by rw [length]; rw [remaining] at bounded; omega)
  have pointer : current.regs.r8.toBitVec=before.regs.r8.toBitVec+BitVec.ofNat 64 (65536-pending.size) := by
    rw [filled.finalRegisters,UInt64.toBitVec_add]
    exact BitVec.add_comm _ _
  simpa only [pointer,BitVec.ofNat_add,BitVec.add_assoc] using member

end Mochi.Machine.Mread
