import MochiMread.AdviceLargeResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- Every admitted direct slice completes its actual entry, optional maintenance, output body and caller return. -/
theorem put_slice_advised_large_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (AdvisedLargeSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have dispatched := put_slice_dispatch_complete_world (PutSlicePreOwned owned base) data base counter initial count
    inputs.code (fun index within => Or.inl (inputs.codeOwned index within))
    (fun index within => Or.inr (Or.inr ⟨index,within,rfl⟩)) inputs.pre_separate inputs.slots inputs.counterWord
    (by simpa only [←inputs.sizeEq] using inputs.lengthAdmitted)
    (by simpa only [←inputs.sizeEq] using inputs.offsetAdmitted) inputs.small maps
    (fun current output => admission current output 209 (by decide))
  apply eventually_trans adviceMachine _ _ _ dispatched
  rintro ⟨⟨before,pc⟩,output⟩ entry
  have position := entry.continuation
  change pc=base+235 at position
  subst pc
  have sameWorld := entry.output
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have code := entry.code_preserved owned inputs.code inputs.codeOwned inputs.separate
  let post := fun state : MachineState => state.data.dmem=before.dmem ∧
    state.data.zmms=before.zmms ∧ state.data.regs=before.regs
  have sized : runsWith (optionalCpuEngine errorCpu) (base+664) post 2 ⟨before,base+235⟩ := by
    apply put_slice_large_length_exec (optionalCpuEngine errorCpu) error_scalar_executor before base
      (base+664) 0 post code
      ⟨relative_pc_ne base 235 664 (by decide) (by decide) (by decide),
       relative_pc_ne base 242 664 (by decide) (by decide) (by decide)⟩
      (by rw [entry.length]; exact inputs.large)
    intro current memory vectors registers
    exact runsWith_stop (optionalCpuEngine errorCpu) (base+664) post 0
      ⟨current,base+664⟩ rfl ⟨memory,vectors,registers⟩
  have reached := advice_cpu_block_world (base+664) post 2 ⟨before,base+235⟩ ⟨initial,none⟩ rfl sized
  apply eventually_trans adviceMachine _ _ _ reached
  rintro ⟨⟨caller,pc⟩,output⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+664 at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  change caller.dmem=before.dmem at memory
  change caller.zmms=before.zmms at vectors
  change caller.regs=before.regs at registers
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have originalResources : PutSliceWideLargeBodyResources before base pending selected :=
    entry.large_body_resources inputs separate (by
      intro current output offset listed
      apply admission current output offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega)
  have resources : PutSliceWideLargeBodyResources caller base pending selected := {
    pendingResources := {
      code := by simpa only [memory] using originalResources.pendingResources.code
      payloadRead := by simpa only [memory] using originalResources.pendingResources.payloadRead
      bounded := originalResources.pendingResources.bounded
      admission := originalResources.pendingResources.admission
    }
    countWord := by simpa only [memory] using originalResources.countWord
    selectedRead := by simpa only [memory,registers] using originalResources.selectedRead
    selectedSeparate := by simpa only [registers] using originalResources.selectedSeparate
    selectedBound := originalResources.selectedBound
    selectedPositive := originalResources.selectedPositive
    selectedCount := by simpa only [registers] using originalResources.selectedCount
    directAdmission := originalResources.directAdmission
  }
  have body := advice_wide_eventually _ _ (wide_error_output_eventually _ _
    (put_slice_wide_large_body_world caller initial base pending selected resources))
  apply eventually_trans adviceMachine _ _ _ body
  rintro ⟨⟨after,pc⟩,output⟩ result
  rcases result with completed | failed
  · have position := completed.atReturn
    change pc=base+631 at position
    subst pc
    have clearFrame : WordFrame (putSliceWideClearedData before base) (putSliceWideClearedData caller base) := by
      refine ⟨?_,vectors,?_,?_,?_,?_,?_,?_,?_⟩
      · change Mem.storeInt caller.dmem (base+2119776).toBitVec 8 0=
          Mem.storeInt before.dmem (base+2119776).toBitVec 8 0
        rw [memory]
      all_goals rw [show (putSliceWideClearedData caller base).regs=caller.regs by rfl,
        show (putSliceWideClearedData before base).regs=before.regs by rfl,registers]
    have native := put_slice_advised_large_return_exec inputs entry
      (parser_frame_trans clearFrame completed.frame)
    have returned := advice_cpu_block_world stop
      (BufferedSliceReturn retained data base ByteArray.empty
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0))
      5 ⟨after,base+631⟩ output completed.live native
    apply eventually_weaken adviceMachine _ _ _ ?_ returned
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

/-- Every finite prefix of the original direct slice with optional maintenance is safe. -/
theorem put_slice_advised_large_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (AdvisedLargeSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_advised_large_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

/-- The original direct slice with optional maintenance has an inhabited complete result. -/
theorem put_slice_advised_large_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, AdvisedLargeSliceResult retained data base stop bytes pending counter initial final :=
  advice_eventually_witness _ _ (put_slice_advised_large_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

end Mochi.Machine.Mread
