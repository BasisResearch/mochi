import MochiMread.TextAdviceComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The original XOR initializes the actual descriptor index. -/
theorem text_latin_advice_index_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+119≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := 0} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+122⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+119⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_119 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  apply resume
  all_goals simp [BitVec.xor_self]

/-- The complete original advice path includes its native index initialization. -/
theorem text_latin_advice_entry_world (data : MachineData) (base : Int64)
    (world : OutputWorld) (count : Nat) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count)
    (writable : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some old)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually textMachine (TextAdviceComplete data base count world)
      ⟨⟨data,base+119⟩,⟨world,none⟩⟩ := by
  let post := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
      state.data.regs={data.regs with r8 := 0}
  have indexed : runsWith (optionalCpuEngine textCpu) (base+122) post 1 ⟨data,base+119⟩ := by
    apply text_latin_advice_index_exec data base (base+122) 0 post code
      (relative_pc_ne base 119 122 (by decide) (by decide) (by decide))
    intro current memory vectors registers
    exact runsWith_stop (optionalCpuEngine textCpu) (base+122) post 0 ⟨current,base+122⟩ rfl
      ⟨memory,vectors,registers⟩
  have reached := text_cpu_block_world (base+122) post 1 ⟨data,base+119⟩ ⟨world,none⟩ rfl indexed
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+122 at position
  subst pc
  change output=⟨world,none⟩ at sameWorld
  subst output
  change current.dmem=data.dmem at memory
  change current.zmms=data.zmms at vectors
  change current.regs={data.regs with r8 := 0} at registers
  have completed := text_latin_advice_complete_world current base world count old
    (by simpa only [memory] using code) (by simpa only [memory] using maps)
    (by rw [registers]) (by simpa only [memory] using writable) admission
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  refine ⟨result.continuation,?_,result.counter,result.output⟩
  constructor
  · refine ⟨?_,result.frame.frame.vectors.trans vectors,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [memory] using result.frame.frame.memory
    · simpa only [registers] using result.frame.frame.stack
    · simpa only [registers] using result.frame.frame.rbp
    · simpa only [registers] using result.frame.frame.r9
    · simpa only [registers] using result.frame.frame.r12
    · simpa only [registers] using result.frame.frame.r13
    · simpa only [registers] using result.frame.frame.r14
    · simpa only [registers] using result.frame.frame.r15
  · exact result.frame.table
  · exact result.frame.advice
  · exact result.frame.cursor

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_index_exec
#print axioms Mochi.Machine.Mread.text_latin_advice_entry_world
