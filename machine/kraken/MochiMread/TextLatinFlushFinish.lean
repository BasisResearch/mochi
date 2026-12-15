import MochiMread.TextLatinFlushContract

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem TextLatinFlushResources.finish (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray)
    (resources : TextLatinFlushResources caller base payload)
    (data : MachineData) (output : OutputWorld)
    (frame : WordFrame caller data)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (buffer : data.regs.r10=caller.regs.r10)
    (descriptor : data.regs.rdi=1)
    (source : data.regs.r8=caller.regs.r8)
    (ending : data.regs.r9=caller.regs.r9)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually textMachine (TextLatinFlushResult caller base initial payload)
      ⟨⟨data,base+341⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec readerPutTextBytes := by
    simpa only [frame.memory] using resources.code
  let tailPost := fun state : MachineState => WordFrame caller state.data ∧
    state.data.regs.rdx=0 ∧ state.data.regs.rcx=1 ∧
    state.data.regs.r10=caller.regs.r10 ∧
    state.data.regs.r8=caller.regs.r8 ∧ state.data.regs.r9=caller.regs.r9 ∧ state.data.regs.rdi=1
  have completed : runsWith (optionalCpuEngine textCpu) (base+239) tailPost 7 ⟨data,base+341⟩ := by
    apply text_latin_flush_finished_response_exec
      data base (base+239) 0 tailPost code (by
        intro offset member
        have small : offset < 447 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        have different : offset ≠ 239 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 239 (by omega) (by decide) different)
      positive signed allWritten
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    refine ⟨⟨memory.trans frame.memory,vectors.trans frame.vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    · simpa only [registers] using frame.stack
    · simpa only [registers] using frame.rbx
    · simpa only [registers] using frame.rbp
    · simpa only [registers] using frame.r12
    · simpa only [registers] using frame.r13
    · simpa only [registers] using frame.r14
    · simpa only [registers] using frame.r15
    · rw [registers]
    · rw [registers]
    · simpa only [registers] using buffer
    · simpa only [registers] using source
    · simpa only [registers] using ending
    · simpa only [registers] using descriptor
  have reached := text_cpu_block_world (base+239) tailPost 7 ⟨data,base+341⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,facts,sameWorld⟩
  obtain ⟨finalFrame,index,count,finalBuffer,finalSource,finalEnding,finalDescriptor⟩ := facts
  apply Or.inl
  refine ⟨position,?_,finalFrame,index,count,finalBuffer,finalSource,finalEnding,finalDescriptor,?_,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact stdout
  · rw [sameWorld]
    exact stderr


end Mochi.Machine.Mread
