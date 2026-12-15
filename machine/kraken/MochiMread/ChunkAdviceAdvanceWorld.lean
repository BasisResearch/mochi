import MochiMread.ChunkAdviceInvariant
import MochiMread.ChunkAdviceAdvance
import MochiMread.AdviceBounds

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual native back edge advances a bounded descriptor index and preserves the loop frame. -/
theorem put_slice_chunk_advice_advance_world (data current : MachineData) (base : Int64)
    (world : OutputWorld) (count index : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (maps : PutSliceAdviceMaps data.dmem base count)
    (live : index<count) (loop : PutSliceChunkAdviceLoop data base index current) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=base+(if index+1<count then 576 else 608) ∧
        PutSliceChunkAdviceLoop data base (index+1) final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨current,base+595⟩,⟨world,none⟩⟩ := by
  let target : Int64 := if index+1<count then 576 else 608
  have nextIndex := put_slice_advice_index_next current count index maps.bounded live loop.cursor
  have nativeCount := put_slice_advice_count_nat count maps.bounded
  have currentCode : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    rw [loop.frame.memory]
    exact code
  let post := fun state : MachineState => state.data.dmem=current.dmem ∧
    state.data.zmms=current.zmms ∧ state.data.regs={current.regs with r10 := current.regs.r10+1}
  have native : runsWith (optionalCpuEngine errorCpu) (base+target) post 3
      ⟨current,base+595⟩ := by
    apply put_slice_chunk_advice_advance_exec (optionalCpuEngine errorCpu) error_scalar_executor
      current base (base+target) (UInt64.ofNat count) 0 post currentCode
    · intro offset member
      have different : offset≠576 ∧ offset≠608 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have positive : offset<2^63 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have possible : target=576 ∨ target=608 := by
        dsimp [target]
        split <;> simp only [or_true,true_or]
      rcases possible with first | final
      · rw [first]
        exact relative_pc_ne base offset 576 (by omega) (by decide) different.1
      · rw [final]
        exact relative_pc_ne base offset 608 (by omega) (by decide) different.2
    · rw [loop.frame.memory,nativeCount]
      exact maps.countWord
    · intro advanced memory vectors registers
      simp only [nextIndex,nativeCount]
      change runsWith (optionalCpuEngine errorCpu) (base+target) post 0
        ⟨advanced,base+target⟩
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,vectors,registers⟩
  have reached := advice_cpu_block_world (base+target) post 3 ⟨current,base+595⟩
    ⟨world,none⟩ rfl native
  apply eventually_weaken adviceMachine _ _ _ ?_ reached
  intro final result
  obtain ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩ := result
  refine ⟨?_,?_,sameWorld⟩
  · by_cases continues : index+1<count
    all_goals simpa only [target,continues,↓reduceIte] using position
  · constructor
    · refine ⟨memory.trans loop.frame.memory,vectors.trans loop.frame.vectors,?_,?_,?_,?_,?_,?_⟩
      · simpa only [registers] using loop.frame.stack
      · simpa only [registers] using loop.frame.r8
      · simpa only [registers] using loop.frame.r9
      · simpa only [registers] using loop.frame.r12
      · simpa only [registers] using loop.frame.r14
      · simpa only [registers] using loop.frame.r15
    · simpa only [registers] using loop.table
    · simpa only [registers] using loop.advice
    · simpa only [registers] using nextIndex

end Mochi.Machine.Mread
