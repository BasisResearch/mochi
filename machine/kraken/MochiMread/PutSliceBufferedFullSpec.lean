import MochiMread.PutSliceBufferedFullWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- On native return, stdout and the actual represented pending bytes equal the unchanged old Lean slice action. -/
theorem full_buffer_slice_refines_old {retained data base stop bytes pending counter initial final}
    (lengthBound : data.regs.rcx.toNat≤bytes.size)
    (offsetBound : data.regs.rdx.toNat≤bytes.size-data.regs.rcx.toNat)
    (result : FullBufferSliceResult retained data base stop bytes pending counter initial final)
    (live : final.world.status=none) :
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=
      (Except.ok (),final.world.output.stdout++
        bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)) := by
  rcases result with returned | failed
  · have stdout : final.world.output.stdout=initial.stdout++pending := by
      apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
      simpa only [Mochi.Impl.BA.toList_append] using returned.2.2.2.1
    rw [stdout,put_slice_good_spec _ _ _ _ lengthBound offsetBound]
  · have impossible : some 3=none := failed.1.symm.trans live
    cases impossible

end Mochi.Machine.Mread
