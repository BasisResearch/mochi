import MochiMread.PutSliceBufferedEntered

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The real source LEA retains ownership of every selected mapped input byte. -/
theorem PutSliceSmallEntered.buffered_source_owned {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ index, index<current.regs.r9.toNat → owned (current.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
  have sourcePointer : current.regs.r8=data.regs.rdi+data.regs.rdx := by rw [entered.registers]
  have lengthWord : current.regs.r9=data.regs.rcx := by rw [entered.registers]
  have offsetBits : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  intro index bounded
  have admittedLength := inputs.lengthAdmitted
  have admittedOffset := inputs.offsetAdmitted
  have inside : data.regs.rdx.toNat+index<bytes.size := by
    rw [lengthWord] at bounded
    omega
  have member := inputs.sourceOwned (data.regs.rdx.toNat+index) inside
  simpa only [sourcePointer,UInt64.toBitVec_add,offsetBits,BitVec.ofNat_add,BitVec.add_assoc] using member

/-- The native shifted input pointer represents exactly the selected fragment of the old immutable byte array. -/
theorem PutSliceSmallEntered.buffered_source_bytes {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    BytesAt current.dmem current.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  have retainedSource : BytesAt current.dmem data.regs.rdi.toBitVec bytes.toList :=
    bytesAt_frame (entered.buffered_original_frame inputs)
      (by simpa only [Mochi.Impl.BA.length_toList] using inputs.sourceOwned) inputs.source
  have selected := put_slice_source_bytes current.dmem data.regs.rdi.toBitVec bytes
    data.regs.rdx.toNat data.regs.rcx.toNat retainedSource inputs.lengthAdmitted inputs.offsetAdmitted
  have sourcePointer : current.regs.r8=data.regs.rdi+data.regs.rdx := by rw [entered.registers]
  have offsetBits : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  simpa only [sourcePointer,UInt64.toBitVec_add,offsetBits] using selected

end Mochi.Machine.Mread
