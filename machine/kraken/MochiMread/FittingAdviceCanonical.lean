import MochiMread.FittingAdviceComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Canonical code and legal mode derive every advisory syscall admission in the complete fitting slice. -/
theorem put_slice_advised_fitting_canonical_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    Eventually adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  apply put_slice_advised_fitting_complete_world retained owned data base stop bytes pending counter initial count
    inputs maps
  intro current output
  exact put_slice_canonical_admission current base 209 output config mode user (by decide) target

/-- Every complete fitting prefix is safe under the derived hardware entry domain. -/
theorem put_slice_advised_fitting_canonical_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∀ steps, safePrefix adviceMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_advised_fitting_canonical_world retained owned data base stop bytes pending counter initial count inputs maps config mode user target)

/-- The complete fitting result is inhabited in the derived hardware entry domain. -/
theorem put_slice_advised_fitting_canonical_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∃ final, AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final :=
  advice_eventually_witness _ _ (put_slice_advised_fitting_canonical_world retained owned data base stop bytes pending counter initial count inputs maps config mode user target)

end Mochi.Machine.Mread
