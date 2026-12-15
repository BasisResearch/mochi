import MochiMread.BufferedAdviceFillingTail
import MochiMread.BufferedAdviceFlushCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The whole original nonfull slice executes both native copies, the inline flush and the complete caller return. -/
theorem put_slice_advised_filling_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (mapCount : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base mapCount)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine
      (FlushCopySliceResult retained data base stop
        (pending++(bytes.extract data.regs.rdx.toNat
          (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size))
        ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
          (65536-pending.size)
          (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have first := put_slice_advised_filling_before_flush_world retained owned data base stop bytes pending counter initial mapCount inputs short overflow maps (fun current output => admission current output 209 (by decide))
  apply eventually_trans adviceMachine _ _ _ first
  rintro ⟨⟨flushing,pc⟩,world⟩ ⟨position,⟨entered,before,copied,filled⟩,sameWorld⟩
  change pc=base+392 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact put_slice_advised_flush_copy_world retained (PutSliceCopyOwned owned data base) data flushing base stop _ _
    (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial
    (filled.inline_resources inputs short overflow (by
      intro current output offset listed
      apply admission current output offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega)) (filled.tail_inputs inputs separate short overflow)

/-- Every finite prefix of the original two-copy slice is safe through its returned or I/O-failure result. -/
theorem put_slice_advised_filling_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (mapCount : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base mapCount)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine
      (FlushCopySliceResult retained data base stop
        (pending++(bytes.extract data.regs.rdx.toNat
          (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size))
        ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
          (65536-pending.size)
          (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_advised_filling_complete_world retained owned data base stop bytes pending counter initial mapCount inputs separate short overflow maps admission)

/-- The complete original two-copy slice has an inhabited native return or exact-prefix failure result. -/
theorem put_slice_advised_filling_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (mapCount : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base mapCount)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[209,419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, FlushCopySliceResult retained data base stop
      (pending++(bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract 0 (65536-pending.size))
      ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
        (65536-pending.size)
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial final :=
  advice_eventually_witness _ _
    (put_slice_advised_filling_complete_world retained owned data base stop bytes pending counter initial mapCount inputs separate short overflow maps admission)

end Mochi.Machine.Mread
