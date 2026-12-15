import MochiMread.FittingAdviceBytes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- Original physical resources derive the complete actual fitting copy after either maintenance branch. -/
theorem PutSliceDispatchComplete.fitting_body_exec
    {retained owned data base stop bytes pending counter world entered}
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    runsWith (optionalCpuEngine errorCpu) (base+631)
      (fun final => ∃ copied : MachineData,
        PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied final.data)
      (21+5*entered.cpu.data.regs.r9.toNat) ⟨entered.cpu.data,base+235⟩ := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  let source : Nat → UInt8 := fun index => selected.toList[index]!
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat inputs.lengthAdmitted inputs.offsetAdmitted
  have code := completed.code_preserved owned inputs.code inputs.codeOwned inputs.separate
  have originalFrame := completed.original_frame owned inputs.separate inputs.counterDisjoint
  have count : Mem.loadInt entered.cpu.data.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
    rw [loadInt_frame _ 8 originalFrame inputs.countOwned]
    exact inputs.countWord
  have sourceBytes := completed.fitting_source_bytes inputs
  apply put_slice_small_body_exec (optionalCpuEngine errorCpu) error_scalar_executor
    (PutSliceCopyOwned owned data base) entered.cpu.data base (base+631) (UInt64.ofNat pending.size)
    source 0 _ code
    (fun index inside => Or.inl (Or.inl (inputs.codeOwned index inside)))
    (fun index inside => Or.inl (Or.inl (completed.fitting_source_owned inputs index inside)))
    (fun index inside => Or.inl (Or.inl (inputs.countOwned index inside)))
    (completed.fitting_copy_disjoint inputs)
    (by
      intro offset listed
      have bounded : offset<631 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega
      exact relative_pc_ne base offset 631 (by omega) (by decide) (by omega))
    (by simpa only [inputs.pending_word] using count)
    (by
      rw [inputs.pending_word]
      have capacity := inputs.pendingBound
      have positive := inputs.nonempty
      omega)
    (by rw [completed.length]; exact inputs.small)
    (by
      intro zero
      have countZero := congrArg UInt64.toNat zero
      rw [completed.length] at countZero
      change data.regs.rcx.toNat=0 at countZero
      have positive := inputs.nonempty
      omega)
    (by
      rw [completed.length,inputs.pending_word]
      have capacity := inputs.pendingBound
      omega)
    (by
      intro index inside
      apply put_slice_source_load entered.cpu.data.dmem entered.cpu.data.regs.r8.toBitVec selected.toList
        sourceBytes index
      simpa only [Mochi.Impl.BA.length_toList,selectedSize,completed.length] using inside)
    (by
      intro index inside
      have countBound : pending.size+index<65536 := by
        rw [completed.length] at inside
        have capacity := inputs.pendingBound
        omega
      obtain ⟨byte,loaded⟩ := inputs.bufferMapped (pending.size+index) countBound
      refine ⟨(byte.toNat : Int),?_⟩
      have address : (base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index=
          (base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index) := by
        change (base+2119808).toBitVec+BitVec.ofNat 64 pending.size+BitVec.ofNat 64 index=_
        rw [BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,Mem.loadInt_one,completed.buffer_frame inputs.bufferSeparate (pending.size+index) countBound,loaded]
      rfl)
  intro copied current copiedFrame copiedVectors copiedRegisters selectedBytes memory vectors registers
  apply runsWith_stop (optionalCpuEngine errorCpu) (base+631)
    (fun final => ∃ copied : MachineData,
      PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied final.data)
    0 ⟨current,base+631⟩ rfl
  exact ⟨copied,copiedFrame,copiedVectors,copiedRegisters,selectedBytes,memory,vectors,registers⟩

end Mochi.Machine.Mread
