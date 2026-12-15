import MochiMread.ChunkOriginalReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

/-- The original large-chunk call returns the unchanged old action with an empty physical buffer and bounded internal counter, or its exact native failure prefix. -/
def ChunkOriginalSliceResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (bytes pending : ByteArray) (initial : OutputWorld) (final : WorldState ProcessWorld) : Prop :=
  (∃ nextCounter : UInt64, nextCounter.toNat≤262143 ∧ final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base ByteArray.empty nextCounter.toNat final.cpu ∧
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=(Except.ok (),final.world.output.stdout) ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤(pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size ∧
      final.world.output.stdout.toList=initial.stdout.toList++
        (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList.take sent)

/-- The actual original function for lengths at least262144 executes entry, pending flush, every repeated chunk and advice loop, and the full caller return. -/
theorem put_slice_chunks_original_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (ChunkOriginalSliceResult retained data base stop bytes pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entry := put_slice_chunk_entry_world (PutSlicePreOwned owned base) data base initial inputs.code
    (fun index inside => Or.inl (inputs.codeOwned index inside)) inputs.pre_separate inputs.slots
    (by simpa only [←inputs.sizeEq] using inputs.lengthAdmitted)
    (by simpa only [←inputs.sizeEq] using inputs.offsetAdmitted) inputs.large
  apply eventually_trans adviceMachine _ _ _ entry
  rintro ⟨⟨entered,pc⟩,world⟩ ⟨position,enteredState,sameWorld⟩
  change pc=base+43 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have pendingResources : PutSliceChunkWidePendingResources entered base pending :=
    { code := bytesAt_frame (enteredState.original_frame inputs) inputs.codeOwned inputs.code
      payloadRead := enteredState.pending_bytes inputs
      bounded := inputs.pendingBound
      admission := by
        intro current output offset listed
        apply admission current output offset
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
        omega }
  have flushed := advice_wide_eventually _ _ (wide_error_output_eventually _ _
    (put_slice_chunk_wide_pending_complete_world entered initial pending base pendingResources (enteredState.count_word inputs)))
  apply eventually_trans adviceMachine _ _ _ flushed
  rintro ⟨⟨after,pc⟩,world⟩ result
  rcases result with completed | failed
  · have position := completed.atContinuation
    change pc=base+464 at position
    subst pc
    have clearing := advice_cpu_block_world (base+475)
      (fun state => PutSliceChunkOriginalReady data entered state.data base)
      1 ⟨after,base+464⟩ world completed.live
      (put_slice_chunk_original_ready_exec inputs enteredState completed.frame completed.r8 completed.r9)
    apply eventually_trans adviceMachine _ _ _ clearing
    rintro ⟨⟨caller,pc⟩,copyWorld⟩ ⟨position,ready,sameWorld⟩
    change pc=base+475 at position
    subst pc
    change copyWorld=world at sameWorld
    subst copyWorld
    let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
    have selectedSize : selected.size=data.regs.rcx.toNat :=
      put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
    have resources := ready.chunks_resources inputs separate maps (by
      intro current output offset listed
      apply admission current output offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega)
    have repeated := put_slice_chunks_complete_world caller base world.output selected count counter resources
      (by rw [selectedSize]; have large := inputs.large; omega)
      (ready.selected_size inputs).symm inputs.counterInitialBound (ready.counter_word inputs)
    have sameWorld : world=⟨world.output,none⟩ := by
      have alive := completed.live
      cases world with
      | mk output status =>
        change status=none at alive
        subst status
        rfl
    rw [←sameWorld] at repeated
    apply eventually_trans adviceMachine _ _ _ repeated
    rintro ⟨⟨current,pc⟩,currentWorld⟩ repeatedResult
    rcases repeatedResult with success | failed
    · have position := success.atReturn
      change pc=base+631 at position
      subst pc
      obtain ⟨nextCounter,bounded,counterWord⟩ := success.counterWord
      have returned := advice_cpu_block_world stop
        (BufferedSliceReturn retained data base ByteArray.empty nextCounter.toNat)
        5 ⟨current,base+631⟩ currentWorld success.live
        (put_slice_chunks_original_return_exec success ready inputs nextCounter counterWord)
      apply eventually_weaken adviceMachine _ _ _ ?_ returned
      rintro final ⟨position,native,sameWorld⟩
      refine Or.inl ⟨nextCounter,bounded,position,?_,native,?_,?_⟩
      · rw [sameWorld]
        exact success.live
      · apply put_slice_large_refines_old bytes pending data initial final.world.output
          inputs.lengthAdmitted inputs.offsetAdmitted
        rw [sameWorld,success.stdout,completed.stdout]
        simp only [selected,Mochi.Impl.BA.toList_append,List.append_assoc]
      · rw [sameWorld,success.stderr]
        exact completed.stderr
    · obtain ⟨status,stderr,sent,sentBound,stdout⟩ := failed
      apply Eventually.done
      refine Or.inr ⟨status,stderr.trans completed.stderr,pending.size+sent,?_,?_⟩
      · rw [ByteArray.size_append]
        simpa only [selected] using Nat.add_le_add_left sentBound pending.size
      · rw [Mochi.Impl.BA.toList_append,←Mochi.Impl.BA.length_toList pending,List.take_length_add_append]
        rw [stdout,completed.stdout,List.append_assoc]
  · obtain ⟨status,stderr,sent,sentBound,stdout⟩ := failed
    apply Eventually.done
    refine Or.inr ⟨status,stderr,sent,?_,?_⟩
    · rw [ByteArray.size_append]
      omega
    · rw [Mochi.Impl.BA.toList_append,List.take_append_of_le_length
        (by simpa only [Mochi.Impl.BA.length_toList] using sentBound)]
      exact stdout

/-- Every finite prefix of the complete original large-chunk call is safe. -/
theorem put_slice_chunks_original_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (ChunkOriginalSliceResult retained data base stop bytes pending initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_chunks_original_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

/-- The complete original large-chunk call has an inhabited returned old action or exact-prefix failure. -/
theorem put_slice_chunks_original_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, ChunkOriginalSliceResult retained data base stop bytes pending initial final :=
  advice_eventually_witness _ _ (put_slice_chunks_original_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

end Mochi.Machine.Mread
