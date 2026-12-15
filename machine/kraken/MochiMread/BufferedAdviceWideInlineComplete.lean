import MochiMread.WideOutputAgreement
import MochiMread.PutSliceInlineComplete
import MochiMread.BufferedAdviceWideInlineLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual inline flush entry and all kernel retries preserve the full input RAM and remaining copy arguments. -/
theorem put_slice_advised_wide_inline_complete_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceInlineResources caller base payload) :
    Eventually wideOutputMachine (PutSliceInlineResult caller initial payload base)
      ⟨⟨caller,base+392⟩,⟨initial,none⟩⟩ := by
  let post := fun state : MachineState =>
    state.data.dmem=caller.dmem ∧ state.data.zmms=caller.zmms ∧
      state.data.regs={caller.regs with
        rax := 1,
        rdi := 1,
        rsi := UInt64.ofBitVec (base+2119808).toBitVec,
        rdx := 65536}
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+419) post 5 ⟨caller,base+392⟩ := by
    apply put_slice_flush_prepare_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      caller base (base+419) 0 post resources.code (by
        intro offset member
        have small : offset<419 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 419 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := runsWith_wide_output_world (base+419) post 5 ⟨caller,base+392⟩ ⟨initial,none⟩ rfl prepared
  apply eventually_trans wideOutputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+419 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have frame : WordFrame caller current := ⟨memory,vectors,
    by rw [registers],by rw [registers],by rw [registers],
    by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  apply put_slice_advised_wide_inline_loop_world caller initial payload base resources payload.size 0
    ⟨⟨current,base+419⟩,⟨initial,none⟩⟩ (by rw [resources.full]; omega)
  refine ⟨rfl,frame,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · rw [registers]
  · rw [registers]
  · rw [registers]
  · rw [registers]
  · rw [registers]
  · rw [registers,resources.full]
    rfl
  · rw [registers]
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
  · omega
  · simp only [List.take_zero,List.append_nil]

/-- Every finite prefix of the actual inline flush is admitted through its returned or failed result. -/
theorem put_slice_advised_wide_inline_complete_safe (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceInlineResources caller base payload) :
    ∀ steps, safePrefix wideOutputMachine (PutSliceInlineResult caller initial payload base)
      steps ⟨⟨caller,base+392⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_advised_wide_inline_complete_world caller initial payload base resources)

/-- The complete inline flush has an inhabited result under the existing Linux output model. -/
theorem put_slice_advised_wide_inline_complete_witness (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceInlineResources caller base payload) :
    ∃ final, PutSliceInlineResult caller initial payload base final :=
  wide_output_eventually_witness _ _ (put_slice_advised_wide_inline_complete_world caller initial payload base resources)

end Mochi.Machine.Mread
