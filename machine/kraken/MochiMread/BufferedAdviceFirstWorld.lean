import MochiMread.BufferedAdviceFirstSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The original nonfull-buffer slice executes its entry and first copy into the actual inline flush with the complete physical checkpoint. -/
theorem put_slice_advised_filling_before_flush_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (mapCount : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base mapCount)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∃ input : Input OutputWorld,
      input.state=⟨cpu,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (fun final => final.cpu.pc=base+392 ∧
      (∃ entered before copied,
        PutSliceAdvisedFirstFilled owned data entered before copied final.cpu.data base counter bytes pending initial) ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have start := put_slice_advised_partial_before_copy_world retained owned data base stop bytes pending counter initial mapCount inputs short maps admission
  apply eventually_trans adviceMachine _ _ _ start
  rintro ⟨⟨before,pc⟩,world⟩ ⟨position,⟨entered,prepared⟩,sameWorld⟩
  change pc=base+280 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have copied := advice_cpu_block_world (base+392)
    (fun state => ∃ copied, PutSliceAdvisedFirstFilled owned data entered before copied state.data base counter bytes pending initial)
    (16+5*(65536-pending.size)) ⟨before,base+280⟩ ⟨initial,none⟩ rfl
    (prepared.filling_exec inputs short overflow)
  apply eventually_weaken adviceMachine _ _ _ ?_ copied
  rintro final ⟨position,⟨copied,filled⟩,sameWorld⟩
  exact ⟨position,⟨entered,before,copied,filled⟩,sameWorld⟩

end Mochi.Machine.Mread
