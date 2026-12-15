import MochiMread.PutSliceSmallWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The complete native buffered slice realizes the old guarded action as live stdout followed by its exact represented pending bytes. -/
theorem put_slice_small_refines_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    Eventually errorMachine (fun final =>
      (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run (initial.stdout++pending)=
        (Except.ok (),final.world.output.stdout++
          (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))) ∧
      final.cpu.pc=stop ∧ PutSliceSmallReturn retained data base bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := put_slice_small_complete_world retained owned data base stop bytes pending counter initial inputs
  apply eventually_weaken errorMachine _ _ _ ?_ completed
  rintro final ⟨position,returned,sameWorld⟩
  refine ⟨?_,position,returned,sameWorld⟩
  rw [sameWorld]
  simpa only [ByteArray.append_assoc] using
    put_slice_good_spec bytes (initial.stdout++pending) data.regs.rdx.toNat data.regs.rcx.toNat
      inputs.lengthAdmitted inputs.offsetAdmitted

/-- Every finite native prefix of the whole admitted buffered slice is safe while realizing the unchanged old action. -/
theorem put_slice_small_refines_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    ∀ steps, safePrefix errorMachine (fun final =>
      (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run (initial.stdout++pending)=
        (Except.ok (),final.world.output.stdout++
          (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))) ∧
      final.cpu.pc=stop ∧ PutSliceSmallReturn retained data base bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_small_refines_world retained owned data base stop bytes pending counter initial inputs)

/-- Every admitted buffered slice has an inhabited complete native return realizing the old guarded action. -/
theorem put_slice_small_refines_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    ∃ final : WorldState ProcessWorld,
      (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run (initial.stdout++pending)=
        (Except.ok (),final.world.output.stdout++
          (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))) ∧
      final.cpu.pc=stop ∧ PutSliceSmallReturn retained data base bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩ :=
  error_eventually_witness _ _
    (put_slice_small_refines_world retained owned data base stop bytes pending counter initial inputs)

end Mochi.Machine.Mread
