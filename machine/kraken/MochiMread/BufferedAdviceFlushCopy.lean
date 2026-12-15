import MochiMread.BufferedAdviceTailTransfer
import MochiMread.BufferedAdviceWideInlineComplete
import MochiMread.PutSliceBufferedFlushCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Every actual inline write and final-copy instruction realizes the complete physical return or exact I/O-failure prefix. -/
theorem put_slice_advised_flush_copy_world (retained owned : BitVec 64 → Prop) (data flushing : MachineData)
    (base stop : Int64) (payload remaining : ByteArray) (touched : Nat) (initial : OutputWorld)
    (resources : PutSliceInlineResources flushing base payload)
    (inputs : AdvisedBufferedSliceTailInputs retained owned data (putSliceFlushedCopyData flushing) base stop remaining touched) :
    Eventually adviceMachine (FlushCopySliceResult retained data base stop payload remaining touched initial)
      ⟨⟨flushing,base+392⟩,⟨initial,none⟩⟩ := by
  have flushed := advice_wide_eventually _ _ (wide_error_output_eventually _ _
    (put_slice_advised_wide_inline_complete_world flushing initial payload base resources))
  apply eventually_trans adviceMachine _ _ _ flushed
  rintro ⟨⟨after,pc⟩,world⟩ result
  rcases result with completed | failed
  · have position := completed.atContinuation
    change pc=base+438 at position
    subst pc
    have moved := advice_cpu_block_world (base+304)
      (fun state => AdvisedBufferedSliceTailInputs retained owned data state.data base stop remaining touched)
      4 ⟨after,base+438⟩ world completed.live
      (put_slice_advised_flushed_tail_exec inputs after completed.frame completed.r8 completed.r9 completed.r10 completed.count)
    apply eventually_trans adviceMachine _ _ _ moved
    rintro ⟨⟨copying,pc⟩,copyWorld⟩ ⟨position,ready,sameWorld⟩
    change pc=base+304 at position
    subst pc
    change copyWorld=world at sameWorld
    have returned := advice_cpu_block_world stop (BufferedSliceReturn retained data base remaining touched)
      (12+5*remaining.size) ⟨copying,base+304⟩ copyWorld
      (by rw [sameWorld]; exact completed.live) ready.complete_exec
    apply eventually_weaken adviceMachine _ _ _ ?_ returned
    rintro final ⟨position,native,finalWorld⟩
    refine Or.inl ⟨position,?_,native,?_,?_⟩
    · rw [finalWorld,sameWorld]
      exact completed.live
    · rw [finalWorld,sameWorld]
      exact completed.stdout
    · rw [finalWorld,sameWorld]
      exact completed.stderr
  · exact Eventually.done _ (Or.inr failed)

/-- Every finite prefix of the actual flush and final copy is admitted through its proved result. -/
theorem put_slice_advised_flush_copy_safe (retained owned : BitVec 64 → Prop) (data flushing : MachineData)
    (base stop : Int64) (payload remaining : ByteArray) (touched : Nat) (initial : OutputWorld)
    (resources : PutSliceInlineResources flushing base payload)
    (inputs : AdvisedBufferedSliceTailInputs retained owned data (putSliceFlushedCopyData flushing) base stop remaining touched) :
    ∀ steps, safePrefix adviceMachine (FlushCopySliceResult retained data base stop payload remaining touched initial)
      steps ⟨⟨flushing,base+392⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_advised_flush_copy_world retained owned data flushing base stop payload remaining touched initial resources inputs)

/-- The complete actual inline flush and final copy have an inhabited result. -/
theorem put_slice_advised_flush_copy_witness (retained owned : BitVec 64 → Prop) (data flushing : MachineData)
    (base stop : Int64) (payload remaining : ByteArray) (touched : Nat) (initial : OutputWorld)
    (resources : PutSliceInlineResources flushing base payload)
    (inputs : AdvisedBufferedSliceTailInputs retained owned data (putSliceFlushedCopyData flushing) base stop remaining touched) :
    ∃ final, FlushCopySliceResult retained data base stop payload remaining touched initial final :=
  advice_eventually_witness _ _
    (put_slice_advised_flush_copy_world retained owned data flushing base stop payload remaining touched initial resources inputs)

end Mochi.Machine.Mread
