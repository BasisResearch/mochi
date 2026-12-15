import MochiMread.TextAdviceInvariant
import MochiMread.TextAdviceAdvance
import MochiMread.AdviceBounds

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual native back edge advances a bounded descriptor index and preserves the loop frame. -/
theorem text_latin_advice_advance_world (data current : MachineData) (base : Int64)
    (world : OutputWorld) (count index : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count)
    (live : index<count) (loop : TextAdviceLoop data base index current) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if index+1<count then 144 else 175) ∧
        TextAdviceLoop data base (index+1) final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨current,base+162⟩,⟨world,none⟩⟩ := by
  let target : Int64 := if index+1<count then 144 else 175
  have nextIndex := text_advice_index_next current count index maps.bounded live loop.cursor
  have nativeCount := put_slice_advice_count_nat count maps.bounded
  have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
    rw [loop.frame.memory]
    exact code
  let post := fun state : MachineState => state.data.dmem=current.dmem ∧
    state.data.zmms=current.zmms ∧ state.data.regs={current.regs with r8 := current.regs.r8+1}
  have native : runsWith (optionalCpuEngine textCpu) (base+target) post 3
      ⟨current,base+162⟩ := by
    apply text_latin_advice_advance_exec (optionalCpuEngine textCpu) text_scalar_executor
      current base (base+target) (UInt64.ofNat count) 0 post currentCode
    · intro offset member
      have different : offset≠144 ∧ offset≠175 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have positive : offset<2^63 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have possible : target=144 ∨ target=175 := by
        dsimp [target]
        split <;> simp only [or_true,true_or]
      rcases possible with first | final
      · rw [first]
        exact relative_pc_ne base offset 144 (by omega) (by decide) different.1
      · rw [final]
        exact relative_pc_ne base offset 175 (by omega) (by decide) different.2
    · rw [loop.frame.memory,nativeCount]
      exact text_advice_count_word _ base count maps
    · intro advanced memory vectors registers
      simp only [nextIndex,nativeCount]
      change runsWith (optionalCpuEngine textCpu) (base+target) post 0
        ⟨advanced,base+target⟩
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,vectors,registers⟩
  have reached := text_cpu_block_world (base+target) post 3 ⟨current,base+162⟩
    ⟨world,none⟩ rfl native
  apply eventually_weaken textMachine _ _ _ ?_ reached
  intro final result
  obtain ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩ := result
  refine ⟨?_,?_,sameWorld⟩
  · by_cases continues : index+1<count
    all_goals simpa only [target,continues,↓reduceIte] using position
  · constructor
    · refine ⟨memory.trans loop.frame.memory,vectors.trans loop.frame.vectors,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa only [registers] using loop.frame.stack
      · simpa only [registers] using loop.frame.rbp
      · simpa only [registers] using loop.frame.r9
      · simpa only [registers] using loop.frame.r12
      · simpa only [registers] using loop.frame.r13
      · simpa only [registers] using loop.frame.r14
      · simpa only [registers] using loop.frame.r15
    · simpa only [registers] using loop.table
    · simpa only [registers] using loop.advice
    · simpa only [registers] using nextIndex

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_advance_world
