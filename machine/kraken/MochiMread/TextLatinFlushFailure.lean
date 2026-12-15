import MochiMread.TextLatinFlushResponse

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_flush_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+376⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually textMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+361⟩,world⟩ := by
  let preparedPost := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.regs.rax=231 ∧ state.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine textCpu) (base+376) preparedPost 4 ⟨data,base+361⟩ := by
    apply text_latin_flush_exit_prepare_exec
      data base (base+376) 0 preparedPost code
      ⟨relative_pc_ne base 361 376 (by decide) (by decide) (by decide),
       relative_pc_ne base 363 376 (by decide) (by decide) (by decide),
       relative_pc_ne base 368 376 (by decide) (by decide) (by decide),
       relative_pc_ne base 373 376 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := text_cpu_block_world (base+376) preparedPost 4 ⟨data,base+361⟩ world live prepared
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+376 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
    simpa only [memory] using code
  have ended := wide_output_exit_step_at current (base+376) world live
    (text_native_syscall_fetch_376 _ base currentCode) number (admission current)
  refine .step _ _ (text_wide_output_step _ _ ended) ?_
  intro final result
  refine Eventually.done final ?_
  exact ⟨by simpa only [status,show (3 : UInt64).toNat%256=3 by rfl] using result.1,result.2.1⟩


theorem text_latin_flush_bad_response_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+376⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually textMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+341⟩,world⟩ := by
  have classified : runsWith (optionalCpuEngine textCpu) (base+361)
      (fun state => state.data.dmem=data.dmem) 2 ⟨data,base+341⟩ := by
    apply text_latin_flush_response_exec (optionalCpuEngine textCpu) text_scalar_executor
      data base (base+361) 0 _ code
      ⟨relative_pc_ne base 341 361 (by decide) (by decide) (by decide),
       relative_pc_ne base 344 361 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simpa only [bad,↓reduceIte,runsWith] using memory
  have reached := text_cpu_block_world (base+361) _ 2 ⟨data,base+341⟩ world live classified
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+361 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
    simpa only [memory] using code
  exact text_latin_flush_exit_world current base world live currentCode admission


end Mochi.Machine.Mread
