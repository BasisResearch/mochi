import MochiMread.PutSliceBufferedTailTransfer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The actual inline flush and remaining copy either return the represented suffix or exit with the exact flushed-output prefix. -/
def FlushCopySliceResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (payload remaining : ByteArray) (touched : Nat) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base remaining touched final.cpu ∧
    final.world.output.stdout.toList=initial.stdout.toList++payload.toList ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList++payload.toList.take sent)

/-- Every actual inline write and final-copy instruction realizes the complete physical return or exact I/O-failure prefix. -/
theorem put_slice_flush_copy_world (retained owned : BitVec 64 → Prop) (data flushing : MachineData)
    (base stop : Int64) (payload remaining : ByteArray) (touched : Nat) (initial : OutputWorld)
    (resources : PutSliceInlineResources flushing base payload)
    (inputs : BufferedSliceTailInputs retained owned data (putSliceFlushedCopyData flushing) base stop remaining touched) :
    Eventually errorMachine (FlushCopySliceResult retained data base stop payload remaining touched initial)
      ⟨⟨flushing,base+392⟩,⟨initial,none⟩⟩ := by
  have flushed := error_output_eventually _ _
    (put_slice_inline_complete_world flushing initial payload base resources)
  apply eventually_trans errorMachine _ _ _ flushed
  rintro ⟨⟨after,pc⟩,world⟩ result
  rcases result with completed | failed
  · have position := completed.atContinuation
    change pc=base+438 at position
    subst pc
    have moved := error_cpu_block_world (base+304)
      (fun state => BufferedSliceTailInputs retained owned data state.data base stop remaining touched)
      4 ⟨after,base+438⟩ world completed.live
      (put_slice_flushed_tail_exec inputs after completed.frame completed.r8 completed.r9 completed.r10 completed.count)
    apply eventually_trans errorMachine _ _ _ moved
    rintro ⟨⟨copying,pc⟩,copyWorld⟩ ⟨position,ready,sameWorld⟩
    change pc=base+304 at position
    subst pc
    change copyWorld=world at sameWorld
    have returned := error_cpu_block_world stop (BufferedSliceReturn retained data base remaining touched)
      (12+5*remaining.size) ⟨copying,base+304⟩ copyWorld
      (by rw [sameWorld]; exact completed.live) ready.complete_exec
    apply eventually_weaken errorMachine _ _ _ ?_ returned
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
theorem put_slice_flush_copy_safe (retained owned : BitVec 64 → Prop) (data flushing : MachineData)
    (base stop : Int64) (payload remaining : ByteArray) (touched : Nat) (initial : OutputWorld)
    (resources : PutSliceInlineResources flushing base payload)
    (inputs : BufferedSliceTailInputs retained owned data (putSliceFlushedCopyData flushing) base stop remaining touched) :
    ∀ steps, safePrefix errorMachine (FlushCopySliceResult retained data base stop payload remaining touched initial)
      steps ⟨⟨flushing,base+392⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_flush_copy_world retained owned data flushing base stop payload remaining touched initial resources inputs)

/-- The complete actual inline flush and final copy have an inhabited result. -/
theorem put_slice_flush_copy_witness (retained owned : BitVec 64 → Prop) (data flushing : MachineData)
    (base stop : Int64) (payload remaining : ByteArray) (touched : Nat) (initial : OutputWorld)
    (resources : PutSliceInlineResources flushing base payload)
    (inputs : BufferedSliceTailInputs retained owned data (putSliceFlushedCopyData flushing) base stop remaining touched) :
    ∃ final, FlushCopySliceResult retained data base stop payload remaining touched initial final :=
  error_eventually_witness _ _
    (put_slice_flush_copy_world retained owned data flushing base stop payload remaining touched initial resources inputs)

/-- Native stdout and represented pending bytes realize the unchanged old action whenever the physical fragments concatenate to the old selected slice. -/
theorem flush_copy_slice_refines_old {retained data base stop payload remaining touched initial final}
    (bytes pending : ByteArray)
    (lengthBound : data.regs.rcx.toNat≤bytes.size)
    (offsetBound : data.regs.rdx.toNat≤bytes.size-data.regs.rcx.toNat)
    (split : payload++remaining=pending++bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat))
    (result : FlushCopySliceResult retained data base stop payload remaining touched initial final)
    (live : final.world.status=none) :
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=
      (Except.ok (),final.world.output.stdout++remaining) := by
  rcases result with returned | failed
  · have combined := congrArg ByteArray.toList split
    simp only [Mochi.Impl.BA.toList_append] at combined
    have expected : final.world.output.stdout++remaining=
        (initial.stdout++pending)++bytes.extract data.regs.rdx.toNat
          (data.regs.rdx.toNat+data.regs.rcx.toNat) := by
      apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
      simp only [Mochi.Impl.BA.toList_append]
      rw [returned.2.2.2.1]
      simp only [List.append_assoc]
      exact congrArg (fun tail => initial.stdout.toList++tail) combined
    rw [put_slice_good_spec _ _ _ _ lengthBound offsetBound,expected]
  · have impossible : some 3=none := failed.1.symm.trans live
    cases impossible

end Mochi.Machine.Mread
