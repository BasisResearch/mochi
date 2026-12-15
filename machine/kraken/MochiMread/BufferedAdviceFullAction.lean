import MochiMread.BufferedAdviceAction

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- A full physical buffer and the following small slice realize the unchanged old action after optional maintenance. -/
theorem put_slice_advised_full_action_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have native := put_slice_advised_full_buffer_complete_world retained owned data base stop bytes pending counter initial count
    inputs full maps admission
  apply eventually_weaken adviceMachine _ _ _ ?_ native
  intro final result
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have bounded : selected.size≤65536 := by
    rw [selectedSize]
    have small := inputs.small
    omega
  exact advised_flush_copy_bounded_result pending selected bounded inputs.lengthAdmitted inputs.offsetAdmitted rfl result

/-- Every native full-buffer prefix is safe through its complete old-action result. -/
theorem put_slice_advised_full_action_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_advised_full_action_world retained owned data base stop bytes pending counter initial count inputs full maps admission)

/-- A returned old-action result or exact-prefix failure is inhabited for the full-buffer path. -/
theorem put_slice_advised_full_action_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final :=
  advice_eventually_witness _ _ (put_slice_advised_full_action_world retained owned data base stop bytes pending counter initial count inputs full maps admission)

end Mochi.Machine.Mread
