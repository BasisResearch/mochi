import MochiMread.ChunkOutputComplete
import MochiMread.ChunkTickAdvance

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- One complete native selected-fragment output followed by maintenance and the outer-loop advance. -/
structure PutSliceChunkStepSuccess (data : MachineData) (base : Int64) (counter : UInt64)
    (initial : OutputWorld) (payload : ByteArray) (final : WorldState ProcessWorld) : Prop where
  continuation : final.cpu.pc=base+
    (if data.regs.r9.toBitVec-(putSliceChunkWord data.regs.r9).toBitVec=0#64 then 631 else 475)
  frame : PutSliceChunkAdviceFrame
    {data with
      dmem := Mem.storeInt data.dmem (base+2119552).toBitVec 8
        (if (putSliceChunkWord data.regs.r9+counter).toNat≤262143
          then (putSliceChunkWord data.regs.r9+counter).toBitVec.toInt else 0)
      regs := {data.regs with
        r8 := data.regs.r8+putSliceChunkWord data.regs.r9
        r9 := data.regs.r9-putSliceChunkWord data.regs.r9
        r12 := putSliceChunkWord data.regs.r9}}
    final.cpu.data
  counter : Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=
    some (if (putSliceChunkWord data.regs.r9+counter).toNat≤262143
      then ((putSliceChunkWord data.regs.r9+counter).toNat : Int) else 0)
  live : final.world.status=none
  stdout : final.world.output.stdout.toList=initial.stdout.toList++payload.toList
  stderr : final.world.output.stderr=initial.stderr

/-- Exact success or exact observed fragment prefix at native exit3. -/
def PutSliceChunkStepResult (data : MachineData) (base : Int64) (counter : UInt64)
    (initial : OutputWorld) (payload : ByteArray) (final : WorldState ProcessWorld) : Prop :=
  PutSliceChunkStepSuccess data base counter initial payload final ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList++payload.toList.take sent)

/-- Every selected positive fragment executes native selection, all write replies, optional advice and the real outer back edge. -/
theorem put_slice_chunk_step_world (data : MachineData) (base : Int64) (counter : UInt64)
    (initial : OutputWorld) (payload : ByteArray) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (readable : BytesAt data.dmem data.regs.r8.toBitVec payload.toList)
    (positive : 0<data.regs.r9.toNat)
    (size : payload.size=(putSliceChunkWord data.regs.r9).toNat)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem (base+2119552).toBitVec 8
        (putSliceChunkWord data.regs.r9+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (PutSliceChunkStepResult data base counter initial payload)
      ⟨⟨data,base+475⟩,⟨initial,none⟩⟩ := by
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with
      rsi := data.regs.r8
      r12 := putSliceChunkWord data.regs.r9
      r10 := putSliceChunkWord data.regs.r9}
  have native : runsWith (optionalCpuEngine errorCpu) (base+496) post 6 ⟨data,base+475⟩ := by
    apply put_slice_chunk_select_exec (optionalCpuEngine errorCpu) error_scalar_executor data base (base+496)
      0 post code (by
        intro offset listed
        have bound : offset<496 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
          omega
        exact relative_pc_ne base offset 496 (by omega) (by decide) (by omega))
    intro selected memory vectors registers
    exact runsWith_stop _ _ post 0 _ rfl ⟨memory,vectors,registers⟩
  have selection := advice_cpu_block_world (base+496) post 6 ⟨data,base+475⟩ ⟨initial,none⟩ rfl native
  apply eventually_trans adviceMachine _ _ _ selection
  rintro ⟨⟨selected,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+496 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change selected.dmem=data.dmem at memory
  change selected.zmms=data.zmms at vectors
  change selected.regs={data.regs with
    rsi := data.regs.r8
    r12 := putSliceChunkWord data.regs.r9
    r10 := putSliceChunkWord data.regs.r9} at registers
  have resources : PutSliceChunkOutputResources selected base payload :=
    { code := by simpa only [memory] using code
      payloadRead := by simpa only [memory,registers] using readable
      bounded := by rw [size,put_slice_chunk_word_toNat]; exact Nat.min_le_right _ _
      admission := by
        intro current output offset listed
        apply admission current output offset
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
        omega }
  have emitted := advice_wide_eventually _ _ (wide_error_output_eventually _ _
    (put_slice_chunk_output_complete_world selected initial payload base resources
      (by rw [size]; exact (put_slice_chunk_progress data.regs.r9 positive).1)
      (by rw [registers]; exact size.symm)))
  apply eventually_trans adviceMachine _ _ _ emitted
  rintro ⟨⟨written,pc⟩,world⟩ result
  rcases result with complete | failed
  · have position := complete.atContinuation
    change pc=base+524 at position
    subst pc
    have writtenMemory : written.dmem=data.dmem := complete.frame.memory.trans memory
    have writtenVectors : written.zmms=data.zmms := complete.frame.vectors.trans vectors
    have r8 : written.regs.r8=data.regs.r8 := by simpa only [registers] using complete.r8
    have r9 : written.regs.r9=data.regs.r9 := by simpa only [registers] using complete.r9
    have r12 : written.regs.r12=putSliceChunkWord data.regs.r9 := by
      simpa only [registers] using complete.frame.r12
    have writtenCode : BytesAt written.dmem base.toBitVec readerPutSliceBytes := by
      simpa only [writtenMemory] using code
    have maintained := put_slice_chunk_tick_advance_world written base counter world.output count writtenCode
      (by simpa only [writtenMemory] using counterWord)
      (by simpa only [writtenMemory,r12] using maps) complete.remaining
      (fun current output => admission current output 593 (by decide))
    have alive := complete.live
    change world.status=none at alive
    cases world with
    | mk output status =>
      change status=none at alive
      subst status
      apply eventually_weaken adviceMachine _ _ _ ?_ maintained
      intro final continued
      apply Or.inl
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · simpa only [r9,r12] using continued.continuation
      · refine ⟨?_,continued.frame.vectors.trans writtenVectors,?_,?_,?_,?_,?_,?_⟩
        · simpa only [writtenMemory,r12] using continued.frame.memory
        · have stack := continued.frame.stack
          change final.cpu.data.regs.rsp=written.regs.rsp at stack
          exact stack.trans (by simpa only [registers] using complete.frame.stack)
        · simpa only [r8,r12] using continued.frame.r8
        · simpa only [r9,r12] using continued.frame.r9
        · simpa only [r12] using continued.frame.r12
        · exact continued.frame.r14.trans (by simpa only [registers] using complete.frame.r14)
        · exact continued.frame.r15.trans (by simpa only [registers] using complete.frame.r15)
      · simpa only [r12] using continued.counter
      · rw [continued.output]
      · rw [continued.output]
        exact complete.stdout
      · rw [continued.output]
        exact complete.stderr
  · exact Eventually.done _ (Or.inr failed)

end Mochi.Machine.Mread
