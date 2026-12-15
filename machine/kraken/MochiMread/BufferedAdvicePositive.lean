import MochiMread.BufferedAdviceCanonical

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Both native positive-length output strategies refine the same unchanged old slice action after optional maintenance. -/
theorem put_slice_advised_positive_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  rcases inputs with buffered | direct
  · apply put_slice_advised_bounded_complete_world retained owned data base stop bytes pending counter initial count
      buffered separate maps
    intro current output offset listed
    apply admission current output offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
    omega
  · have native := put_slice_advised_large_complete_world retained owned data base stop bytes pending counter initial count
      direct separate maps (by
        intro current output offset listed
        apply admission current output offset
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
        omega)
    exact eventually_weaken adviceMachine _ _ _ (fun _ => advised_large_bounded_result) native

/-- Every prefix of either complete positive-length strategy is safe. -/
theorem put_slice_advised_positive_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_advised_positive_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

/-- Either complete positive-length strategy has an inhabited returned old action or exact-prefix failure. -/
theorem put_slice_advised_positive_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter ∨
      PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final :=
  advice_eventually_witness _ _ (put_slice_advised_positive_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

end Mochi.Machine.Mread
