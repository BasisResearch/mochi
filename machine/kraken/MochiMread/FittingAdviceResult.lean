import MochiMread.FittingAdviceReturn
import MochiMread.PutSliceBufferedAction

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The unchanged old slice action with its represented pending bytes and either physical counter outcome. -/
def AdvisedBoundedSliceResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (∃ pendingBytes : ByteArray, pendingBytes.size≤65536 ∧ final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base pendingBytes (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) final.cpu ∧
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=(Except.ok (),final.world.output.stdout++pendingBytes) ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤(pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size ∧
      final.world.output.stdout.toList=initial.stdout.toList++
        (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList.take sent)


/-- The new native contract equals the unchanged preceding contract within its original sum bound. -/
theorem advised_bounded_slice_result_eq (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (bounded : counter.toNat+data.regs.rcx.toNat≤262143) :
    AdvisedBoundedSliceResult retained data base stop bytes pending counter initial =
      BoundedSliceResult retained data base stop bytes pending counter initial := by
  have sum : (data.regs.rcx+counter).toNat=counter.toNat+data.regs.rcx.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  funext final
  simp only [AdvisedBoundedSliceResult,BoundedSliceResult,sum,bounded,↓reduceIte]

/-- Every complete advised direct slice realizes the common unchanged old-action contract. -/
theorem advised_large_bounded_result
    {retained data base stop bytes pending counter initial final}
    (result : AdvisedLargeSliceResult retained data base stop bytes pending counter initial final) :
    AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final := by
  rcases result with returned | failed
  · obtain ⟨position,live,native,action,stderr⟩ := returned
    refine Or.inl ⟨ByteArray.empty,(by decide),position,live,native,?_,stderr⟩
    simpa only [ByteArray.append_empty] using action
  · exact Or.inr failed

/-- A complete fitting return accounts for the old action entirely in its exact physical pending buffer. -/
theorem advised_fitting_bounded_result
    {retained owned data base stop bytes pending counter initial final}
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (position : final.cpu.pc=stop)
    (native : BufferedSliceReturn retained data base
      (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) final.cpu)
    (sameWorld : final.world=⟨initial,none⟩) :
    AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final := by
  have selectedSize : (bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat)).size=data.regs.rcx.toNat :=
    put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat inputs.lengthAdmitted inputs.offsetAdmitted
  refine Or.inl ⟨pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat),
    ?_,position,?_,native,?_,?_⟩
  · rw [ByteArray.size_append,selectedSize]
    exact inputs.pendingBound
  · rw [sameWorld]
  · rw [sameWorld]
    simpa only [ByteArray.append_assoc] using
      put_slice_good_spec bytes (initial.stdout++pending) data.regs.rdx.toNat data.regs.rcx.toNat
        inputs.lengthAdmitted inputs.offsetAdmitted
  · rw [sameWorld]

end Mochi.Machine.Mread
