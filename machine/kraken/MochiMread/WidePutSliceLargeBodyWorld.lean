import MochiMread.WideOutputAgreement
import MochiMread.WidePutSliceLargeBodyResult
import MochiMread.ParseLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The actual pending flush, count clear and all direct writes reach the shared epilogue or an exact failure prefix. -/
theorem put_slice_wide_large_body_world (caller : MachineData) (initial : OutputWorld)
    (base : Int64) (pending selected : ByteArray)
    (resources : PutSliceWideLargeBodyResources caller base pending selected) :
    Eventually wideOutputMachine (PutSliceWideLargeBodyResult caller initial base pending selected)
      ⟨⟨caller,base+664⟩,⟨initial,none⟩⟩ := by
  have flushed := put_slice_wide_pending_complete_world caller initial pending base
    resources.pendingResources resources.countWord
  apply eventually_trans wideOutputMachine _ _ _ flushed
  rintro ⟨⟨after,pc⟩,⟨output,status⟩⟩ result
  rcases result with completed | failed
  · have position := completed.atContinuation
    change pc=base+760 at position
    subst pc
    have alive := completed.live
    change status=none at alive
    subst status
    have pendingMemory : after.dmem=caller.dmem := completed.frame.memory
    have code : BytesAt after.dmem base.toBitVec readerPutSliceBytes := by
      simpa only [pendingMemory] using resources.pendingResources.code
    have writable : Mem.loadInt after.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
      simpa only [pendingMemory] using resources.countWord
    let post := fun state : MachineState =>
      state.data.dmem=Mem.storeInt after.dmem (base+2119776).toBitVec 8 0 ∧
      state.data.zmms=after.zmms ∧ state.data.regs={after.regs with rdi := 1}
    have cleared : runsWith (optionalCpuEngine kernelCpu) (base+784) post 3 ⟨after,base+760⟩ := by
      apply put_slice_large_clear_start_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
        after base (base+784) (pending.size : Int) 0 post code (by
          intro offset member
          have small : offset<784 := by
            simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
            omega
          exact relative_pc_ne base offset 784 (by omega) (by decide) (by omega)) writable
      intro current memory vectors registers
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,vectors,registers⟩
    have reached := runsWith_wide_output_world (base+784) post 3 ⟨after,base+760⟩
      ⟨output,none⟩ rfl cleared
    apply eventually_trans wideOutputMachine _ _ _ reached
    rintro ⟨⟨ready,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
    change pc=base+784 at position
    subst pc
    change world=⟨output,none⟩ at sameWorld
    subst world
    change ready.dmem=Mem.storeInt after.dmem (base+2119776).toBitVec 8 0 ∧
      ready.zmms=after.zmms ∧ ready.regs={after.regs with rdi := 1} at facts
    obtain ⟨memory,vectors,registers⟩ := facts
    have clearFrame : WordFrame (putSliceWideClearedData caller base) ready :=
      ⟨by simpa only [putSliceWideClearedData,pendingMemory] using memory,
       vectors.trans completed.frame.vectors,
       by simpa only [registers,putSliceWideClearedData] using completed.frame.stack,
       by simpa only [registers,putSliceWideClearedData] using completed.frame.rbx,
       by simpa only [registers,putSliceWideClearedData] using completed.frame.rbp,
       by simpa only [registers,putSliceWideClearedData] using completed.frame.r12,
       by simpa only [registers,putSliceWideClearedData] using completed.frame.r13,
       by simpa only [registers,putSliceWideClearedData] using completed.frame.r14,
       by simpa only [registers,putSliceWideClearedData] using completed.frame.r15⟩
    have directResources : PutSliceWideDirectResources ready base caller.regs.r8 selected :=
      ⟨by rw [clearFrame.memory]; exact put_slice_wide_cleared_code caller base resources.pendingResources.code,
       by rw [clearFrame.memory]; exact resources.cleared_source,
       resources.selectedBound,resources.directAdmission⟩
    have r8 : ready.regs.r8=caller.regs.r8 := by simpa only [registers] using completed.r8
    have r9 : ready.regs.r9=caller.regs.r9 := by simpa only [registers] using completed.r9
    have r10 : ready.regs.r10=caller.regs.r10 := by simpa only [registers] using completed.r10
    have descriptor : ready.regs.rdi=1 := by rw [registers]
    have written := put_slice_wide_direct_complete_world ready output caller.regs.r8 selected base
      directResources resources.selectedPositive (by rw [r9]; exact resources.selectedCount) r8 descriptor
    apply eventually_weaken wideOutputMachine _ _ _ ?_ written
    intro final result
    rcases result with returned | failed
    · apply Or.inl
      refine ⟨returned.atContinuation,returned.live,parser_frame_trans clearFrame returned.frame,
        returned.r10.trans r10,returned.remaining,returned.cursor,?_,returned.stderr.trans completed.stderr⟩
      rw [returned.stdout,completed.stdout,Mochi.Impl.BA.toList_append,List.append_assoc]
    · exact put_slice_wide_large_direct_failure_result output completed.stdout completed.stderr failed
  · exact Eventually.done _ (put_slice_wide_large_pending_failure_result failed)

/-- Every finite prefix of the actual large body is safe. -/
theorem put_slice_wide_large_body_safe (caller : MachineData) (initial : OutputWorld)
    (base : Int64) (pending selected : ByteArray)
    (resources : PutSliceWideLargeBodyResources caller base pending selected) :
    ∀ steps, safePrefix wideOutputMachine (PutSliceWideLargeBodyResult caller initial base pending selected)
      steps ⟨⟨caller,base+664⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_wide_large_body_world caller initial base pending selected resources)

/-- The complete large-body result is inhabited. -/
theorem put_slice_wide_large_body_witness (caller : MachineData) (initial : OutputWorld)
    (base : Int64) (pending selected : ByteArray)
    (resources : PutSliceWideLargeBodyResources caller base pending selected) :
    ∃ final, PutSliceWideLargeBodyResult caller initial base pending selected final :=
  wide_output_eventually_witness _ _ (put_slice_wide_large_body_world caller initial base pending selected resources)

end Mochi.Machine.Mread
