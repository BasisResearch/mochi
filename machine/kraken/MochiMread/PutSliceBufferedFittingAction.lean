import MochiMread.PutSliceBufferedAction

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The preceding complete fitting-slice theorem realizes the common old-action and physical pending-buffer contract. -/
theorem put_slice_fitting_action_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (fits : pending.size+data.regs.rcx.toNat≤65536) :
    Eventually errorMachine (BoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have native := put_slice_small_complete_world retained (PutSlicePrefixOwned owned base pending)
    data base stop bytes pending counter initial (inputs.fitting_inputs fits)
  apply eventually_weaken errorMachine _ _ _ ?_ native
  rintro final ⟨position,returned,sameWorld⟩
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have bounded : (pending++selected).size≤65536 := by
    rw [ByteArray.size_append,selectedSize]
    exact fits
  have physical : BufferedSliceReturn retained data base (pending++selected)
      (counter.toNat+data.regs.rcx.toNat) final.cpu := by
    refine ⟨⟨data.regs.rcx.toUInt8,returned.caller⟩,returned.vectors,?_,?_,returned.buffer⟩
    · simpa only [ByteArray.size_append,selectedSize,Int.natCast_add] using returned.count
    · simpa only [Int.natCast_add] using returned.counterWord
  have outputBytes : (initial.stdout++pending)++selected=
      final.world.output.stdout++(pending++selected) := by
    rw [sameWorld]
    apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
    simp only [Mochi.Impl.BA.toList_append,List.append_assoc]
  have action : (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=(Except.ok (),final.world.output.stdout++(pending++selected)) := by
    have oldAction : (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
        (initial.stdout++pending)=(Except.ok (),(initial.stdout++pending)++selected) :=
      put_slice_good_spec _ _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
    rw [oldAction,outputBytes]
  refine Or.inl ⟨pending++selected,bounded,position,?_,physical,action,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]

end Mochi.Machine.Mread
