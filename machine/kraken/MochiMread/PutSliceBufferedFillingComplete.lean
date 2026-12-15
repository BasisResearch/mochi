import MochiMread.PutSliceBufferedFillingTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The whole original nonfull slice executes both native copies, the inline flush and the complete caller return. -/
theorem put_slice_filling_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually errorMachine
      (FlushCopySliceResult retained data base stop
        (pending++(bytes.extract data.regs.rdx.toNat
          (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size))
        ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
          (65536-pending.size)
          (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
        (counter.toNat+data.regs.rcx.toNat) initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have first := put_slice_filling_before_flush_world retained owned data base stop bytes pending counter initial inputs short overflow
  apply eventually_trans errorMachine _ _ _ first
  rintro ⟨⟨flushing,pc⟩,world⟩ ⟨position,⟨entered,before,copied,filled⟩,sameWorld⟩
  change pc=base+392 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact put_slice_flush_copy_world retained (PutSliceCopyOwned owned data base) data flushing base stop _ _
    (counter.toNat+data.regs.rcx.toNat) initial
    (filled.inline_resources inputs short overflow admission) (filled.tail_inputs inputs separate short overflow)

/-- Every finite prefix of the original two-copy slice is safe through its returned or I/O-failure result. -/
theorem put_slice_filling_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix errorMachine
      (FlushCopySliceResult retained data base stop
        (pending++(bytes.extract data.regs.rdx.toNat
          (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size))
        ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
          (65536-pending.size)
          (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
        (counter.toNat+data.regs.rcx.toNat) initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_filling_complete_world retained owned data base stop bytes pending counter initial inputs separate short overflow admission)

/-- The complete original two-copy slice has an inhabited native return or exact-prefix failure result. -/
theorem put_slice_filling_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, FlushCopySliceResult retained data base stop
      (pending++(bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size))
      ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
        (65536-pending.size)
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
      (counter.toNat+data.regs.rcx.toNat) initial final :=
  error_eventually_witness _ _
    (put_slice_filling_complete_world retained owned data base stop bytes pending counter initial inputs separate short overflow admission)

end Mochi.Machine.Mread
