import MochiMread.PutSliceZeroComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The normal empty-slice return retains every declared original byte and the full caller frame. -/
theorem put_slice_zero_caller_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (inputs : PutSliceZeroInputs owned data base stop counter)
    (final : MachineState)
    (returned : U8Result {data with dmem := (putSlicePrologueData data).dmem} counter final) :
    ByteReturn owned data counter.toUInt8 final ∧ final.data.zmms=data.zmms := by
  have frame := put_slice_prologue_frame owned data inputs.separate
  have word := ByteReturn.ofWord owned returned
  refine ⟨⟨word.value,?_,word.stack,word.rbx,word.rbp,word.r12,word.r13,word.r14,word.r15⟩,returned.2.2.1⟩
  intro p member
  exact (word.memory p member).trans (frame p member)

/-- All27 actual empty-slice instructions preserve the unchanged guarded Lean action and native caller frame. -/
theorem put_slice_zero_refines_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (bytes output : ByteArray)
    (inputs : PutSliceZeroInputs owned data base stop counter) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    runsWith (optionalCpuEngine errorCpu) stop (fun final =>
      (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧
      ByteReturn owned data counter.toUInt8 final ∧ final.data.zmms=data.zmms) 27 ⟨data,base⟩ := by
  have completed := put_slice_zero_complete_exec owned data base stop counter inputs
  apply runsWith_post_mono (h := completed)
  intro final returned
  have specification := put_slice_zero_spec bytes output data.regs.rdx.toNat
    (by simpa only [sizeEq] using inputs.offsetBound)
  have lengthZero : data.regs.rcx.toNat=0 := by rw [inputs.empty]; rfl
  exact ⟨by simpa only [lengthZero] using specification,
    put_slice_zero_caller_frame owned data base stop counter inputs final returned⟩

/-- An admitted empty slice returns through its whole native body while keeping the live process output world. -/
theorem put_slice_zero_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceZeroInputs owned data base stop counter) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    Eventually errorMachine (fun final => final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
          (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧
        final.cpu.data.zmms=data.zmms) ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  error_cpu_block_world _ _ 27 _ ⟨initial,none⟩ rfl
    (put_slice_zero_refines_exec owned data base stop counter bytes output inputs sizeEq)

/-- Every finite native prefix of the complete admitted empty slice is safe. -/
theorem put_slice_zero_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceZeroInputs owned data base stop counter) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    ∀ steps, safePrefix errorMachine (fun final => final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
          (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧
        final.cpu.data.zmms=data.zmms) ∧
      final.world=⟨initial,none⟩) steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_zero_world owned data base stop counter bytes output initial inputs sizeEq)

/-- The admitted empty slice has an inhabited complete native caller return. -/
theorem put_slice_zero_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceZeroInputs owned data base stop counter) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
          (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧
        final.cpu.data.zmms=data.zmms) ∧ final.world=⟨initial,none⟩ :=
  error_eventually_witness _ _ (put_slice_zero_world owned data base stop counter bytes output initial inputs sizeEq)

end Mochi.Machine.Mread
