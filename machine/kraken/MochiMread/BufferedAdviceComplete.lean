import MochiMread.BufferedAdviceFitting
import MochiMread.BufferedAdviceFullCanonical
import MochiMread.BufferedAdviceFillingComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Every admitted positive slice through 32767 bytes realizes the unchanged old action for every pending-buffer size through 65536. -/
theorem put_slice_advised_bounded_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (mapCount : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base mapCount)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have selectedBound : selected.size≤65536 := by rw [selectedSize]; have small := inputs.small; omega
  by_cases full : pending.size=65536
  · exact put_slice_advised_full_action_world retained owned data base stop bytes pending counter initial mapCount inputs full maps admission
  · by_cases fits : pending.size+data.regs.rcx.toNat≤65536
    · exact put_slice_advised_fitting_complete_world retained (PutSlicePrefixOwned owned base pending)
        data base stop bytes pending counter initial mapCount (inputs.fitting_inputs fits) maps
        (fun current output => admission current output 209 (by decide))
    · have short : pending.size<65536 := by have bounded := inputs.pendingBound; omega
      have overflow : 65536-pending.size<data.regs.rcx.toNat := by omega
      let payload := pending++selected.extract 0 (65536-pending.size)
      let remaining := selected.extract (65536-pending.size) selected.size
      have remainingSize : remaining.size=selected.size-(65536-pending.size) := by
        rw [ByteArray.size_extract,Nat.min_self]
      have remainingBound : remaining.size≤65536 := by rw [remainingSize]; omega
      have pieces := congrArg ByteArray.toList (put_slice_split_bytes selected (65536-pending.size))
      simp only [Mochi.Impl.BA.toList_append] at pieces
      have split : payload++remaining=pending++selected := by
        apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
        simp only [payload,remaining,Mochi.Impl.BA.toList_append,List.append_assoc]
        exact congrArg (fun tail => pending.toList++tail) pieces
      have native := put_slice_advised_filling_complete_world retained owned data base stop bytes pending counter initial mapCount
        inputs separate short overflow maps admission
      apply eventually_weaken adviceMachine _ _ _ ?_ native
      intro final result
      exact advised_flush_copy_bounded_result payload remaining remainingBound inputs.lengthAdmitted inputs.offsetAdmitted split result

/-- Every finite native prefix of every admitted positive bounded slice is safe through its complete old-action result. -/
theorem put_slice_advised_bounded_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (mapCount : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base mapCount)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_advised_bounded_complete_world retained owned data base stop bytes pending counter initial mapCount inputs separate maps admission)

/-- Every admitted positive bounded slice has an inhabited returned old-action or exact-prefix I/O-failure result. -/
theorem put_slice_advised_bounded_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (mapCount : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base mapCount)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final :=
  advice_eventually_witness _ _
    (put_slice_advised_bounded_complete_world retained owned data base stop bytes pending counter initial mapCount inputs separate maps admission)

end Mochi.Machine.Mread
