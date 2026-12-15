import MochiMread.WideOutputAgreement
import MochiMread.WidePutSliceDirectLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real direct-write argument moves and all partial writes reach the epilogue or the native exit. -/
theorem put_slice_wide_direct_complete_world (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (resources : PutSliceWideDirectResources caller base source payload)
    (positive : 0<payload.size) (count : caller.regs.r9.toNat=payload.size)
    (cursor : caller.regs.r8=source) (descriptor : caller.regs.rdi=1) :
    Eventually wideOutputMachine (PutSliceWideDirectResult caller initial source payload base)
      ⟨⟨caller,base+784⟩,⟨initial,none⟩⟩ := by
  let post := fun state : MachineState =>
    state.data.dmem=caller.dmem ∧ state.data.zmms=caller.zmms ∧
      state.data.regs={caller.regs with rax := caller.regs.rdi,rsi := caller.regs.r8,rdx := caller.regs.r9}
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+793) post 3 ⟨caller,base+784⟩ := by
    apply put_slice_large_direct_prepare_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      caller base (base+793) 0 post resources.code (by
        intro offset member
        have small : offset<793 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 793 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := runsWith_wide_output_world (base+793) post 3 ⟨caller,base+784⟩ ⟨initial,none⟩ rfl prepared
  apply eventually_trans wideOutputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+793 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have frame : WordFrame caller current := ⟨memory,vectors,
    by rw [registers],by rw [registers],by rw [registers],
    by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  apply put_slice_wide_direct_loop_world caller initial source payload base resources payload.size 0
    ⟨⟨current,base+793⟩,⟨initial,none⟩⟩ positive
  refine ⟨rfl,frame,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · rw [registers]
  · rw [registers]
    exact descriptor
  · rw [registers]
    exact descriptor
  · rw [registers]
    exact count
  · rw [registers,cursor]
    simp only [BitVec.add_zero]
  · rw [registers]
  · rw [registers]
  · omega
  · simp only [List.take_zero,List.append_nil]

/-- Every finite direct-write prefix is safe under the existing Linux output model. -/
theorem put_slice_wide_direct_complete_safe (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (resources : PutSliceWideDirectResources caller base source payload)
    (positive : 0<payload.size) (count : caller.regs.r9.toNat=payload.size)
    (cursor : caller.regs.r8=source) (descriptor : caller.regs.rdi=1) :
    ∀ steps, safePrefix wideOutputMachine (PutSliceWideDirectResult caller initial source payload base)
      steps ⟨⟨caller,base+784⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes
    (put_slice_wide_direct_complete_world caller initial source payload base resources positive count cursor descriptor)

/-- The complete direct-write result is inhabited. -/
theorem put_slice_wide_direct_complete_witness (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (resources : PutSliceWideDirectResources caller base source payload)
    (positive : 0<payload.size) (count : caller.regs.r9.toNat=payload.size)
    (cursor : caller.regs.r8=source) (descriptor : caller.regs.rdi=1) :
    ∃ final, PutSliceWideDirectResult caller initial source payload base final :=
  wide_output_eventually_witness _ _
    (put_slice_wide_direct_complete_world caller initial source payload base resources positive count cursor descriptor)

end Mochi.Machine.Mread
