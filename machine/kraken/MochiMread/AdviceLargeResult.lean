import MochiMread.AdviceLargeReturn
import MochiMread.PutSliceLargeSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Original native return and old guarded slice action with either real counter-maintenance outcome. -/
def AdvisedLargeSliceResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base ByteArray.empty
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) final.cpu ∧
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=(Except.ok (),final.world.output.stdout) ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤(pending++bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat)).size ∧
      final.world.output.stdout.toList=initial.stdout.toList++
        (pending++bytes.extract data.regs.rdx.toNat
          (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList.take sent)


/-- Within the preceding sum bound, the new native result predicate equals the unchanged old one. -/
theorem advised_large_slice_result_eq (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (bounded : counter.toNat+data.regs.rcx.toNat≤262143) :
    AdvisedLargeSliceResult retained data base stop bytes pending counter initial =
      LargeSliceResult retained data base stop bytes pending counter initial := by
  have sum : (data.regs.rcx+counter).toNat=counter.toNat+data.regs.rcx.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  funext final
  simp only [AdvisedLargeSliceResult,LargeSliceResult,sum,bounded,↓reduceIte]

/-- The initial counter invariant makes both native guard outcomes use the exact natural sum. -/
theorem PutSliceAdvisedLargeInputs.counter_sum
    {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter) :
    (data.regs.rcx+counter).toNat=counter.toNat+data.regs.rcx.toNat := by
  have counterBound := inputs.counterInitialBound
  have lengthBound := inputs.small
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

end Mochi.Machine.Mread
