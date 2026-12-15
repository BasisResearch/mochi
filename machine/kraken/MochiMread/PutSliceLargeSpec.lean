import MochiMread.PutSliceLargeReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Exact emitted bytes from the real direct path realize the unchanged old guarded slice action. -/
theorem put_slice_large_refines_old (bytes pending : ByteArray) (data : MachineData)
    (initial output : OutputWorld)
    (lengthBound : data.regs.rcx.toNat≤bytes.size)
    (offsetBound : data.regs.rdx.toNat≤bytes.size-data.regs.rcx.toNat)
    (stdout : output.stdout.toList=initial.stdout.toList++
      (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList) :
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=(Except.ok (),output.stdout) := by
  have expected : output.stdout=(initial.stdout++pending)++
      bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat) := by
    apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
    rw [stdout]
    simp only [Mochi.Impl.BA.toList_append,List.append_assoc]
  rw [put_slice_good_spec _ _ _ _ lengthBound offsetBound,expected]

/-- Full native large-slice return with an empty physical pending buffer, or its exact logical-output failure prefix. -/
def LargeSliceResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base ByteArray.empty
      (counter.toNat+data.regs.rcx.toNat) final.cpu ∧
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=(Except.ok (),final.world.output.stdout) ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤(pending++bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat)).size ∧
      final.world.output.stdout.toList=initial.stdout.toList++
        (pending++bytes.extract data.regs.rdx.toNat
          (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList.take sent)

end Mochi.Machine.Mread
