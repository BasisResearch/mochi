import MochiMread.BufferedAdviceFullCopy
import MochiMread.BufferedAdviceWideInlineComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The original native full-buffer slice executes all entry, inline write, copy and caller-return instructions. -/
theorem put_slice_advised_full_buffer_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (FlushCopySliceResult retained data base stop pending
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have started := put_slice_advised_full_before_flush_world retained owned data base stop bytes pending counter initial count
    inputs full maps (fun current output => admission current output 209 (by decide))
  apply eventually_trans adviceMachine _ _ _ started
  rintro ⟨⟨before,pc⟩,world⟩ ⟨position,⟨entered,start⟩,sameWorld⟩
  change pc=base+392 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have resources := start.inline_resources inputs full (by
    intro current output offset listed
    apply admission current output offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
    omega)
  have flushed := advice_wide_eventually _ _ (wide_error_output_eventually _ _
    (put_slice_advised_wide_inline_complete_world before initial pending base resources))
  apply eventually_trans adviceMachine _ _ _ flushed
  rintro ⟨⟨after,pc⟩,world⟩ result
  rcases result with completed | failed
  · have position := completed.atContinuation
    change pc=base+438 at position
    subst pc
    have moved := advice_cpu_block_world (base+304)
      (fun current => PutSliceAdvisedFullCopyReady data entered before current.data base counter initial)
      4 ⟨after,base+438⟩ world completed.live
      (put_slice_advised_full_after_flush_exec inputs start completed.frame completed.r8 completed.r9 completed.r10 completed.count)
    apply eventually_trans adviceMachine _ _ _ moved
    rintro ⟨⟨copying,pc⟩,copyWorld⟩ ⟨position,ready,sameWorld⟩
    change pc=base+304 at position
    subst pc
    change copyWorld=world at sameWorld
    have returned := advice_cpu_block_world stop
      (BufferedSliceReturn retained data base
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0))
      (12+5*(bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
      ⟨copying,base+304⟩ copyWorld (by rw [sameWorld]; exact completed.live) (ready.complete_exec inputs)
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

/-- Every finite native prefix of the complete original full-buffer slice is admitted. -/
theorem put_slice_advised_full_buffer_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (FlushCopySliceResult retained data base stop pending
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_advised_full_buffer_complete_world retained owned data base stop bytes pending counter initial count inputs full maps admission)

/-- The complete full-buffer slice has an inhabited native returned or I/O-failure result. -/
theorem put_slice_advised_full_buffer_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, FlushCopySliceResult retained data base stop pending
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial final :=
  advice_eventually_witness _ _
    (put_slice_advised_full_buffer_complete_world retained owned data base stop bytes pending counter initial count inputs full maps admission)

end Mochi.Machine.Mread
