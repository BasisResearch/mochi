import MochiMread.PutSliceSmallInitialMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The exact memory, vector and register projection produced by the eighteen native entry instructions. -/
structure PutSliceSmallEntered (data : MachineData) (base : Int64) (counter : UInt64)
    (current : MachineData) : Prop where
  memory : current.dmem=Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
    (data.regs.rcx+counter).toBitVec.toInt
  vectors : current.zmms=data.zmms
  registers : current.regs={(putSlicePrologueData data).regs with
    rax := data.regs.rcx+counter,
    rsi := data.regs.rsi-data.regs.rcx,
    r8 := data.regs.rdi+data.regs.rdx,
    r9 := data.regs.rcx}

/-- The original physical resource bundle derives the complete native entry checkpoint. -/
theorem PutSliceSmallInputs.entry_exec {retained owned data base stop bytes pending counter}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    runsWith (optionalCpuEngine errorCpu) (base+235)
      (fun state => PutSliceSmallEntered data base counter state.data) 18 ⟨data,base⟩ := by
  apply put_slice_small_entry_exec (PutSlicePreOwned owned base) data base (base+235) counter 0
    (fun state => PutSliceSmallEntered data base counter state.data) inputs.code
    (fun index bounded => Or.inl (inputs.codeOwned index bounded))
    (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩)) inputs.pre_separate inputs.slots
    (by
      intro offset member
      apply relative_pc_ne base offset 235 (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega) (by decide) (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)) inputs.counterWord
    (by simpa only [←inputs.sizeEq] using inputs.lengthAdmitted)
    (by simpa only [←inputs.sizeEq] using inputs.offsetAdmitted)
    (by have small := inputs.small; omega) inputs.counter_sum.2
  intro current memory vectors registers
  exact runsWith_stop (optionalCpuEngine errorCpu) (base+235)
    (fun state => PutSliceSmallEntered data base counter state.data) 0 ⟨current,base+235⟩ rfl
    ⟨memory,vectors,registers⟩

/-- The exact counter store and four PUSHs retain all declared stable original bytes. -/
theorem PutSliceSmallEntered.original_frame {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ address, owned address → current.dmem.get? address=data.dmem.get? address := by
  intro address member
  rw [entered.memory]
  exact (put_slice_small_counter_frame inputs (data.regs.rcx+counter) address (Or.inl (Or.inl member))).trans
    (put_slice_prologue_frame owned data inputs.separate address member)

/-- The real counter update also retains every newly saved callee-register byte. -/
theorem PutSliceSmallEntered.saved_frame {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ address, PutSliceSavedBytes data address →
      current.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address member
  rw [entered.memory]
  exact put_slice_small_counter_frame inputs (data.regs.rcx+counter) address (Or.inl (Or.inr member))

/-- All mapped output-buffer bytes retain their original contents before the actual copy loop. -/
theorem PutSliceSmallEntered.buffer_frame {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ index, index<65536 → current.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index)=
      data.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index) := by
  intro index bounded
  rw [entered.memory]
  exact (put_slice_small_counter_frame inputs (data.regs.rcx+counter) _ (Or.inr ⟨index,bounded,rfl⟩)).trans
    (put_slice_prologue_frame (PutSlicePreOwned owned base) data inputs.pre_separate _
      (Or.inr (Or.inl ⟨index,bounded,rfl⟩)))

end Mochi.Machine.Mread
