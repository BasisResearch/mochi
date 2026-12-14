import MochiMread.StringMachine
import MochiMread.StringResponse
import MochiMread.StringFullBuffer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The full-buffer flush reaches the common string insertion tail or exits with an exact prefix. -/
def StringFlushReady (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (byte : UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+55 ∧ final.world.status=none ∧
    WordFrame caller final.cpu.data ∧ final.cpu.data.regs.rax=0 ∧ final.cpu.data.regs.rdx=1 ∧
    final.cpu.data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec ∧
    final.cpu.data.regs.r8=caller.regs.r8 ∧ final.cpu.data.regs.r9.toBitVec.take 8=byte.toBitVec ∧ final.cpu.data.regs.rdi=1 ∧
    final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent ≤ payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)

/-- Zero and errno replies follow the real exit path after exactly the emitted prefix. -/
theorem StringFlushResources.failureReady (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (resources : StringFlushResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (fits : sent ≤ payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually stringMachine (StringFlushReady caller base initial payload byte)
      ⟨⟨data,base+101⟩,⟨output,none⟩⟩ := by
  have rejected := put_string_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 144 (by decide))
  apply eventually_weaken stringMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  apply Or.inr
  refine ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

/-- A final positive reply reaches the shared insertion tail with exact frame and output. -/
theorem StringFlushResources.finishReady (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (resources : StringFlushResources caller base payload)
    (data : MachineData) (output : OutputWorld)
    (frame : WordFrame caller data)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (buffer : data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (descriptor : data.regs.rdi=1)
    (source : data.regs.r8=caller.regs.r8)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually stringMachine (StringFlushReady caller base initial payload byte)
      ⟨⟨data,base+101⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec putStringBytes := by
    simpa only [frame.memory] using resources.code
  let tailPost := fun state : MachineState => WordFrame caller state.data ∧
    state.data.regs.rax=0 ∧ state.data.regs.rdx=1 ∧
    state.data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec ∧
    state.data.regs.r8=caller.regs.r8 ∧ state.data.regs.r9.toBitVec.take 8=byte.toBitVec ∧ state.data.regs.rdi=1
  have completed : runsWith (optionalCpuEngine stringCpu) (base+55) tailPost 8 ⟨data,base+101⟩ := by
    apply put_string_final_response_exec (optionalCpuEngine stringCpu) string_scalar_executor
      data base (base+55) 0 tailPost code (by
        intro offset member
        have small : offset < 148 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        have different : offset ≠ 55 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 55 (by omega) (by decide) different)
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
    · simpa only [registers] using character
    · simpa only [registers] using descriptor
  have reached := string_cpu_block_world (base+55) tailPost 8 ⟨data,base+101⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,facts,sameWorld⟩
  obtain ⟨finalFrame,index,count,finalBuffer,finalSource,finalCharacter,finalDescriptor⟩ := facts
  apply Or.inl
  refine ⟨position,?_,finalFrame,index,count,finalBuffer,finalSource,finalCharacter,finalDescriptor,?_,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact stdout
  · rw [sameWorld]
    exact stderr

/-- The descriptor-retaining result refines the established full-buffer result. -/
theorem StringFlushReady.original {caller : MachineData} {base : Int64} {initial : OutputWorld}
    {payload : ByteArray} {byte : UInt8} {final : WorldState ProcessWorld}
    (result : StringFlushReady caller base initial payload byte final) :
    StringFlushResult caller base initial payload byte final := by
  rcases result with result | failed
  · obtain ⟨position,live,frame,index,count,buffer,source,character,descriptor,stdout,stderr⟩ := result
    exact Or.inl ⟨position,live,frame,index,count,buffer,source,character,stdout,stderr⟩
  · exact Or.inr failed

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.StringFlushResources.failureReady
#print axioms Mochi.Machine.Mread.StringFlushResources.finishReady

#print axioms Mochi.Machine.Mread.StringFlushReady.original
