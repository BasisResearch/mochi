import MochiMread.WideOutputAgreement
import MochiMread.ChunkPendingLoop
import MochiMread.ChunkPendingEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The actual large-path pending entry handles empty buffers and every partial-write sequence. -/
theorem put_slice_chunk_wide_pending_complete_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkWidePendingResources caller base payload)
    (countWord : Mem.loadInt caller.dmem (base+2119776).toBitVec 8=some (payload.size : Int)) :
    Eventually wideOutputMachine (PutSliceChunkWidePendingResult caller initial payload base)
      ⟨⟨caller,base+43⟩,⟨initial,none⟩⟩ := by
  let pending := UInt64.ofNat payload.size
  have pendingNat : pending.toNat=payload.size := by
    apply UInt64.toNat_ofNat_of_lt'
    have bounded := resources.bounded
    change payload.size<2^64
    omega
  let post := fun state : MachineState =>
    state.data.dmem=caller.dmem ∧ state.data.zmms=caller.zmms ∧
      state.data.regs={caller.regs with
        rax := if pending.toNat=0 then caller.regs.rax else 1,
        rdi := 1,rsi := UInt64.ofBitVec (base+2119808).toBitVec,rdx := pending}
  have prepared : runsWith (optionalCpuEngine kernelCpu)
      (base+(if pending.toNat=0 then 464 else 95)) post 6 ⟨caller,base+43⟩ := by
    apply put_slice_chunk_pending_entry_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      caller base (base+(if pending.toNat=0 then 464 else 95)) pending 0 post resources.code (by
        intro offset member
        have small : offset<837 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        have different : offset≠464 ∧ offset≠95 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        by_cases empty : pending.toNat=0
        · simp only [empty,↓reduceIte]
          exact relative_pc_ne base offset 464 (by omega) (by decide) different.1
        · simp only [empty,↓reduceIte]
          exact relative_pc_ne base offset 95 (by omega) (by decide) different.2)
      (by simpa only [pendingNat] using countWord)
    intro current memory vectors registers
    exact runsWith_stop _ _ post 0 _ rfl ⟨memory,vectors,registers⟩
  have reached := runsWith_wide_output_world (base+(if pending.toNat=0 then 464 else 95))
    post 6 ⟨caller,base+43⟩ ⟨initial,none⟩ rfl prepared
  apply eventually_trans wideOutputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+(if pending.toNat=0 then 464 else 95) at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have frame : WordFrame caller current := ⟨memory,vectors,
    by rw [registers],by rw [registers],by rw [registers],
    by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  by_cases empty : payload.size=0
  · have pendingZero : pending=0 := by
      apply UInt64.toNat_inj.mp
      change pending.toNat=0
      exact pendingNat.trans empty
    simp only [pendingNat,empty,↓reduceIte]
    apply Eventually.done
    apply Or.inl
    have emptyBytes : payload.toList=[] := List.length_eq_zero_iff.mp (by
      simpa only [Mochi.Impl.BA.length_toList] using empty)
    refine ⟨rfl,rfl,?_,rfl,frame,?_,?_,?_,?_,?_,?_⟩
    · simp only [emptyBytes,List.append_nil]
    · rw [registers]
    · rw [registers]
    · rw [registers]
    · rw [registers,pendingZero]
    · rw [registers,empty]
      simp only [BitVec.add_zero]
    · rw [registers]
  · have positive : 0<payload.size := by omega
    simp only [pendingNat,empty,↓reduceIte]
    apply put_slice_chunk_wide_pending_loop_world caller initial payload base resources payload.size 0
      ⟨⟨current,base+95⟩,⟨initial,none⟩⟩ positive
    refine ⟨rfl,frame,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
    · rw [registers]
    · rw [registers]
    · rw [registers]
    · rw [registers]
      simp only [pendingNat,empty,↓reduceIte]
    · rw [registers]
    · rw [registers]
      exact pendingNat
    · rw [registers]
      simp only [BitVec.add_zero]
    · omega
    · simp only [List.take_zero,List.append_nil]

/-- Every finite pending-buffer prefix is safe. -/
theorem put_slice_chunk_wide_pending_complete_safe (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkWidePendingResources caller base payload)
    (countWord : Mem.loadInt caller.dmem (base+2119776).toBitVec 8=some (payload.size : Int)) :
    ∀ steps, safePrefix wideOutputMachine (PutSliceChunkWidePendingResult caller initial payload base)
      steps ⟨⟨caller,base+43⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_chunk_wide_pending_complete_world caller initial payload base resources countWord)

/-- The large-path pending-buffer result is inhabited. -/
theorem put_slice_chunk_wide_pending_complete_witness (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkWidePendingResources caller base payload)
    (countWord : Mem.loadInt caller.dmem (base+2119776).toBitVec 8=some (payload.size : Int)) :
    ∃ final, PutSliceChunkWidePendingResult caller initial payload base final :=
  wide_output_eventually_witness _ _
    (put_slice_chunk_wide_pending_complete_world caller initial payload base resources countWord)

end Mochi.Machine.Mread
