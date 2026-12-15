import MochiMread.FittingAdviceResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- The whole original fitting slice executes optional maintenance, its exact byte loop and the actual caller return. -/
theorem put_slice_advised_fitting_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∃ input : Input OutputWorld,
      input.state=⟨current,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entry := put_slice_dispatch_complete_world (PutSlicePreOwned owned base) data base counter initial count
    inputs.code (fun index within => Or.inl (inputs.codeOwned index within))
    (fun index within => Or.inr (Or.inr ⟨index,within,rfl⟩)) inputs.pre_separate inputs.slots inputs.counterWord
    (by simpa only [←inputs.sizeEq] using inputs.lengthAdmitted)
    (by simpa only [←inputs.sizeEq] using inputs.offsetAdmitted)
    (by have bounded := inputs.small; omega) maps admission
  apply eventually_trans adviceMachine _ _ _ entry
  rintro ⟨⟨before,pc⟩,output⟩ completed
  have position := completed.continuation
  change pc=base+235 at position
  subst pc
  have sameWorld := completed.output
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have body := advice_cpu_block_world (base+631)
    (fun final => ∃ copied : MachineData,
      PutSliceSmallCopy owned data before base bytes pending copied final.data)
    (21+5*before.regs.r9.toNat) ⟨before,base+235⟩ ⟨initial,none⟩ rfl
    (completed.fitting_body_exec inputs)
  apply eventually_trans adviceMachine _ _ _ body
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,⟨copied,copy⟩,sameWorld⟩
  change pc=base+631 at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have returned := advice_cpu_block_world stop
    (BufferedSliceReturn retained data base
      (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0))
    5 ⟨current,base+631⟩ ⟨initial,none⟩ rfl (copy.advised_epilogue_exec completed inputs)
  apply eventually_weaken adviceMachine _ _ _ ?_ returned
  rintro final ⟨position,native,sameWorld⟩
  exact advised_fitting_bounded_result inputs position native sameWorld

/-- Every finite prefix of the original fitting slice with optional maintenance is safe. -/
theorem put_slice_advised_fitting_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∃ input : Input OutputWorld,
      input.state=⟨current,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_advised_fitting_complete_world retained owned data base stop bytes pending counter initial count inputs maps admission)

/-- The original fitting slice with optional maintenance has an inhabited old-action result. -/
theorem put_slice_advised_fitting_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∃ input : Input OutputWorld,
      input.state=⟨current,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final :=
  advice_eventually_witness _ _ (put_slice_advised_fitting_complete_world retained owned data base stop bytes pending counter initial count inputs maps admission)

end Mochi.Machine.Mread
