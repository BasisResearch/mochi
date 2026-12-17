import MochiMread.TextEscapedLatinComplete
import MochiMread.BufferedAdvicePositive

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem text_slice_positive_world (retained owned : BitVec 64 → Prop) (data : MachineData)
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
    Eventually textMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  text_advice_eventually _ _ (put_slice_advised_positive_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

theorem text_slice_positive_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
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
    ∀ steps, safePrefix textMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_slice_positive_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

theorem text_slice_positive_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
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
    ∃ final, (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial) final :=
  text_eventually_witness _ _ (text_slice_positive_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_slice_positive_world
#print axioms Mochi.Machine.Mread.text_slice_positive_safe
#print axioms Mochi.Machine.Mread.text_slice_positive_witness
