import MochiMread.TextAdviceInvariant
import MochiMread.AdviceBounds
import MochiMread.TextAdviceMapArgs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The four native descriptor loads reach the actual syscall with every live loop value intact. -/
theorem text_latin_advice_prepare_world (data current : MachineData) (base : Int64)
    (world : OutputWorld) (count index : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count)
    (live : index<count) (loop : TextAdviceLoop data base index current) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+160 ∧
        TextAdviceLoop data base index final.cpu.data ∧
        final.cpu.data.regs.rax=28 ∧ final.world=⟨world,none⟩)
      ⟨⟨current,base+144⟩,⟨world,none⟩⟩ := by
  obtain ⟨descriptor,address,length,slot,pointer,size⟩ := text_advice_descriptors _ base count maps index live
  have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
    rw [loop.frame.memory]
    exact code
  let post := fun state : MachineState => state.data.dmem=current.dmem ∧
    state.data.zmms=current.zmms ∧
    state.data.regs={current.regs with rax := 28,rdi := address,rsi := length}
  have native : runsWith (optionalCpuEngine textCpu) (base+160) post 4
      ⟨current,base+144⟩ := by
    apply text_latin_advice_map_args_exec (optionalCpuEngine textCpu) text_scalar_executor
      current base (base+160) descriptor address length 0 post currentCode
    · intro offset member
      have bounded : offset<160 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 160 (by omega) (by decide) (by omega)
    · rw [text_advice_slot_address current base index loop.table loop.cursor,loop.frame.memory]
      exact slot
    · rw [loop.frame.memory]
      exact pointer
    · rw [loop.frame.memory]
      exact size
    · intro prepared memory vectors registers
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,vectors,registers⟩
  have reached := text_cpu_block_world (base+160) post 4 ⟨current,base+144⟩
    ⟨world,none⟩ rfl native
  apply eventually_weaken textMachine _ _ _ ?_ reached
  intro final result
  obtain ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩ := result
  refine ⟨position,?_,?_,sameWorld⟩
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
    · simpa only [registers] using loop.cursor
  · rw [registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_prepare_world
