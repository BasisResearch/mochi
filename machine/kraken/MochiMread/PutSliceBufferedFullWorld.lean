import MochiMread.PutSliceBufferedFullCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The complete native full-buffer call either returns its selected pending bytes or exits with the exact emitted prefix. -/
def FullBufferSliceResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
      (counter.toNat+data.regs.rcx.toNat) final.cpu ∧
    final.world.output.stdout.toList=initial.stdout.toList++pending.toList ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤pending.size ∧
      final.world.output.stdout.toList=initial.stdout.toList++pending.toList.take sent)

/-- The original native full-buffer slice executes all entry, inline write, copy and caller-return instructions. -/
theorem put_slice_full_buffer_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually errorMachine (FullBufferSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have started := put_slice_full_before_flush_world retained owned data base stop bytes pending counter initial inputs full
  apply eventually_trans errorMachine _ _ _ started
  rintro ⟨⟨before,pc⟩,world⟩ ⟨position,⟨entered,start⟩,sameWorld⟩
  change pc=base+392 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have resources := start.inline_resources inputs full admission
  have flushed := error_output_eventually _ _
    (put_slice_inline_complete_world before initial pending base resources)
  apply eventually_trans errorMachine _ _ _ flushed
  rintro ⟨⟨after,pc⟩,world⟩ result
  rcases result with completed | failed
  · have position := completed.atContinuation
    change pc=base+438 at position
    subst pc
    have moved := error_cpu_block_world (base+304)
      (fun current => PutSliceFullCopyReady data entered before current.data base counter)
      4 ⟨after,base+438⟩ world completed.live
      (put_slice_full_after_flush_exec inputs start completed.frame completed.r8 completed.r9 completed.r10 completed.count)
    apply eventually_trans errorMachine _ _ _ moved
    rintro ⟨⟨copying,pc⟩,copyWorld⟩ ⟨position,ready,sameWorld⟩
    change pc=base+304 at position
    subst pc
    change copyWorld=world at sameWorld
    have returned := error_cpu_block_world stop
      (BufferedSliceReturn retained data base
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
        (counter.toNat+data.regs.rcx.toNat))
      (12+5*(bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
      ⟨copying,base+304⟩ copyWorld (by rw [sameWorld]; exact completed.live) (ready.complete_exec inputs)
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

/-- Every finite native prefix of the complete original full-buffer slice is admitted. -/
theorem put_slice_full_buffer_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix errorMachine (FullBufferSliceResult retained data base stop bytes pending counter initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_full_buffer_complete_world retained owned data base stop bytes pending counter initial inputs full admission)

/-- The complete full-buffer slice has an inhabited native returned or I/O-failure result. -/
theorem put_slice_full_buffer_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, FullBufferSliceResult retained data base stop bytes pending counter initial final :=
  error_eventually_witness _ _
    (put_slice_full_buffer_complete_world retained owned data base stop bytes pending counter initial inputs full admission)

end Mochi.Machine.Mread
