import MochiMread.ChunkOutputLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- Actual write setup and every partial write emit the selected positive fragment or its exact native failure prefix. -/
theorem put_slice_chunk_output_complete_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkOutputResources caller base payload)
    (positive : 0<payload.size) (count : caller.regs.r10.toNat=payload.size) :
    Eventually wideOutputMachine (PutSliceChunkOutputResult caller initial payload base)
      ⟨⟨caller,base+496⟩,⟨initial,none⟩⟩ := by
  let post := fun state : MachineState =>
    state.data.dmem=caller.dmem ∧ state.data.zmms=caller.zmms ∧
      state.data.regs={caller.regs with rax := 1,rdi := 1,rdx := caller.regs.r10}
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+509) post 3 ⟨caller,base+496⟩ := by
    apply put_slice_chunk_write_prepare_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      caller base (base+509) 0 post resources.code (by
        intro offset listed
        have bounded : offset<509 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
          omega
        exact relative_pc_ne base offset 509 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    exact runsWith_stop _ _ post 0 _ rfl ⟨memory,vectors,registers⟩
  have reached := runsWith_wide_output_world (base+509) post 3
    ⟨caller,base+496⟩ ⟨initial,none⟩ rfl prepared
  apply eventually_trans wideOutputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+509 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have frame : WordFrame caller current := ⟨memory,vectors,
    by rw [registers],by rw [registers],by rw [registers],
    by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  apply put_slice_chunk_output_loop_world caller initial payload base resources payload.size 0
    ⟨⟨current,base+509⟩,⟨initial,none⟩⟩ positive
  refine ⟨rfl,frame,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · rw [registers]
  · rw [registers]
  · rw [registers]
    exact count
  · rw [registers]
  · rw [registers]
  · rw [registers]
    exact count
  · rw [registers]
    simp only [BitVec.add_zero]
  · omega
  · simp only [List.take_zero,List.append_nil]

/-- Every prefix of the complete selected-fragment write is safe. -/
theorem put_slice_chunk_output_complete_safe (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkOutputResources caller base payload)
    (positive : 0<payload.size) (count : caller.regs.r10.toNat=payload.size) :
    ∀ steps, safePrefix wideOutputMachine (PutSliceChunkOutputResult caller initial payload base)
      steps ⟨⟨caller,base+496⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_chunk_output_complete_world caller initial payload base resources positive count)

/-- Complete selected-fragment output has an inhabited native continuation or exact-prefix failure. -/
theorem put_slice_chunk_output_complete_witness (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkOutputResources caller base payload)
    (positive : 0<payload.size) (count : caller.regs.r10.toNat=payload.size) :
    ∃ final, PutSliceChunkOutputResult caller initial payload base final :=
  wide_output_eventually_witness _ _ (put_slice_chunk_output_complete_world caller initial payload base resources positive count)

end Mochi.Machine.Mread
