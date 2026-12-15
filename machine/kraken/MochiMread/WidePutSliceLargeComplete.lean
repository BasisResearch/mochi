import MochiMread.WidePutSliceLargeStart
import MochiMread.WideOutputAgreement
import MochiMread.PutSliceLargeSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- The complete bounded large native slice executes every entry, flush, direct-write and return instruction. -/
theorem put_slice_wide_large_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually wideErrorMachine (LargeSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entered := wide_error_cpu_block_world (base+664)
    (fun state => PutSliceSmallEntered data base counter state.data) 20 ⟨data,base⟩
    ⟨initial,none⟩ rfl inputs.body_entry_exec
  apply eventually_trans wideErrorMachine _ _ _ entered
  rintro ⟨⟨before,pc⟩,world⟩ ⟨position,entry,sameWorld⟩
  change pc=base+664 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have resources : PutSliceWideLargeBodyResources before base pending selected :=
    entry.wide_large_body_resources inputs separate admission
  have body := wide_error_output_eventually _ _
    (put_slice_wide_large_body_world before initial base pending selected resources)
  apply eventually_trans wideErrorMachine _ _ _ body
  rintro ⟨⟨after,pc⟩,world⟩ result
  rcases result with completed | failed
  · have position := completed.atReturn
    change pc=base+631 at position
    subst pc
    have returned := wide_error_cpu_block_world stop
      (BufferedSliceReturn retained data base ByteArray.empty (counter.toNat+data.regs.rcx.toNat))
      5 ⟨after,base+631⟩ world completed.live
      (put_slice_large_return_exec inputs entry completed.frame)
    apply eventually_weaken wideErrorMachine _ _ _ ?_ returned
    rintro final ⟨position,native,sameWorld⟩
    refine Or.inl ⟨position,?_,native,?_,?_⟩
    · rw [sameWorld]
      exact completed.live
    · apply put_slice_large_refines_old bytes pending data initial final.world.output
        inputs.lengthAdmitted inputs.offsetAdmitted
      rw [sameWorld]
      exact completed.stdout
    · rw [sameWorld]
      exact completed.stderr
  · exact Eventually.done _ (Or.inr failed)

/-- Every finite prefix of the complete bounded large slice is safe. -/
theorem put_slice_wide_large_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix wideErrorMachine (LargeSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_wide_large_complete_world retained owned data base stop bytes pending counter initial inputs separate admission)

/-- The complete bounded large slice has an inhabited returned or failed result. -/
theorem put_slice_wide_large_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, LargeSliceResult retained data base stop bytes pending counter initial final :=
  wide_error_eventually_witness _ _
    (put_slice_wide_large_complete_world retained owned data base stop bytes pending counter initial inputs separate admission)

end Mochi.Machine.Mread
