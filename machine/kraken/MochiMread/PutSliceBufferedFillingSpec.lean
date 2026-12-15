import MochiMread.PutSliceBufferedFillingComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- On native return, the real two-copy output fragments concatenate to exactly the unchanged old Lean slice action. -/
theorem filling_slice_refines_old {retained data base stop bytes pending initial final} {counter : UInt64}
    (lengthBound : data.regs.rcx.toNat≤bytes.size)
    (offsetBound : data.regs.rdx.toNat≤bytes.size-data.regs.rcx.toNat)
    (result : FlushCopySliceResult retained data base stop
      (pending++(bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size))
      ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
        (65536-pending.size)
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
      (counter.toNat+data.regs.rcx.toNat) initial final)
    (live : final.world.status=none) :
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=
      (Except.ok (),final.world.output.stdout++
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
          (65536-pending.size)
          (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size) := by
  apply flush_copy_slice_refines_old bytes pending lengthBound offsetBound _ result live
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have pieces := congrArg ByteArray.toList (put_slice_split_bytes selected (65536-pending.size))
  simp only [Mochi.Impl.BA.toList_append] at pieces
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
  simp only [Mochi.Impl.BA.toList_append,List.append_assoc]
  exact congrArg (fun tail => pending.toList++tail) pieces

end Mochi.Machine.Mread
