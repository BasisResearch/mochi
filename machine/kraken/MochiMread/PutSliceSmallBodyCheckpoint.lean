import MochiMread.PutSliceSmallCopied

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- Original RAM resources derive the complete buffered native body and its exact intermediate and final stores. -/
theorem PutSliceSmallEntered.body_exec {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    runsWith (optionalCpuEngine errorCpu) (base+631)
      (fun final => ∃ copied, PutSliceSmallCopy owned data current base bytes pending copied final.data)
      (21+5*current.regs.r9.toNat) ⟨current,base+235⟩ := by
  let post := fun final : MachineState =>
    ∃ copied, PutSliceSmallCopy owned data current base bytes pending copied final.data
  have lengthWord : current.regs.r9=data.regs.rcx := by rw [entered.registers]
  have pendingSize := inputs.pending_word.1
  apply put_slice_small_body_exec _ error_scalar_executor (PutSliceCopyOwned owned data base)
    current base (base+631) (UInt64.ofNat pending.size)
    (fun index => (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList[index]!)
    0 post
    (bytesAt_frame (entered.original_frame inputs) inputs.codeOwned inputs.code)
    (fun index bounded => Or.inl (Or.inl (inputs.codeOwned index bounded)))
    (fun index bounded => Or.inl (Or.inl (entered.source_owned inputs index bounded)))
    (fun index bounded => Or.inl (Or.inl (inputs.countOwned index bounded)))
    (entered.copy_disjoint inputs)
    (by
      intro offset member
      apply relative_pc_ne base offset 631 (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega) (by decide) (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega))
    (by simpa only [pendingSize] using entered.pending_count inputs)
    (by simpa only [pendingSize] using inputs.pending_word.2)
    (by simpa only [lengthWord] using inputs.small)
    (by
      intro zero
      have zeroNat : data.regs.rcx.toNat=0 := by rw [←lengthWord,zero]; rfl
      have nonempty := inputs.nonempty
      omega)
    (by
      rw [lengthWord,pendingSize]
      have fits := inputs.pendingBound
      omega)
    (by
      intro index bounded
      apply put_slice_source_load current.dmem current.regs.r8.toBitVec
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList
        (entered.source_bytes inputs) index
      rw [Mochi.Impl.BA.length_toList,
        put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat
          inputs.lengthAdmitted inputs.offsetAdmitted]
      simpa only [lengthWord] using bounded)
    (entered.writable_destination inputs)
  intro copied final frame copiedVectors registers selected memory vectors finalRegisters
  exact runsWith_stop (optionalCpuEngine errorCpu) (base+631) post 0 ⟨final,base+631⟩ rfl
    ⟨copied,⟨frame,copiedVectors,registers,selected,memory,vectors,finalRegisters⟩⟩

end Mochi.Machine.Mread
