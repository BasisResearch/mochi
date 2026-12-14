import MochiMread.NumberFailureWorld
import MochiMread.NumberWritePrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine numberCpu numberMachine

/-- The write loop retains the System V frame and its live descending-source sentinel. -/
structure NumberFlushFrame (caller current : MachineData) : Prop extends WordFrame caller current where
  sentinel : current.regs.r10=caller.regs.r10

/-- The full-buffer flush reaches the common number insertion tail or exits with an exact prefix. -/
def NumberFlushResult (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (byte : UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+175 ∧ final.world.status=none ∧
    NumberFlushFrame caller final.cpu.data ∧ final.cpu.data.regs.rax=0 ∧ final.cpu.data.regs.rdx=1 ∧
    final.cpu.data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec ∧
    final.cpu.data.regs.r8=caller.regs.r8 ∧ final.cpu.data.regs.r9.toBitVec.take 8=byte.toBitVec ∧
    final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent ≤ payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)

/-- Stable resources for the write-only part of the numeric loop. -/
structure NumberFlushResources (caller : MachineData) (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec putNumberBytes
  payloadRead : BytesAt caller.dmem (base+2121488).toBitVec payload.toList
  full : payload.size=65536
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [227,266] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- Remaining count, native source registers and the exact observed stdout prefix at write. -/
structure NumberWriteLoop (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (byte : UInt8) (base : Int64) (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+227
  frame : NumberFlushFrame caller state.cpu.data
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=1
  count : state.cpu.data.regs.rdx.toNat=remaining
  pointer : state.cpu.data.regs.rsi=UInt64.ofBitVec
    ((base+2121488).toBitVec+BitVec.ofNat 64 done)
  buffer : state.cpu.data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec
  source : state.cpu.data.regs.r8=caller.regs.r8
  character : state.cpu.data.regs.r9.toBitVec.take 8=byte.toBitVec
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- Zero and errno replies follow the real exit path after exactly the emitted prefix. -/
theorem NumberFlushResources.failure (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (resources : NumberFlushResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (fits : sent ≤ payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually numberMachine (NumberFlushResult caller base initial payload byte)
      ⟨⟨data,base+229⟩,⟨output,none⟩⟩ := by
  have rejected := put_number_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 266 (by decide))
  apply eventually_weaken numberMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  apply Or.inr
  refine ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

/-- A final positive reply reaches the shared insertion tail with exact frame and output. -/
theorem NumberFlushResources.finish (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (resources : NumberFlushResources caller base payload)
    (data : MachineData) (output : OutputWorld)
    (frame : NumberFlushFrame caller data)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (buffer : data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec)
    (source : data.regs.r8=caller.regs.r8)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually numberMachine (NumberFlushResult caller base initial payload byte)
      ⟨⟨data,base+229⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec putNumberBytes := by
    simpa only [frame.memory] using resources.code
  let tailPost := fun state : MachineState => NumberFlushFrame caller state.data ∧
    state.data.regs.rax=0 ∧ state.data.regs.rdx=1 ∧
    state.data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec ∧
    state.data.regs.r8=caller.regs.r8 ∧ state.data.regs.r9.toBitVec.take 8=byte.toBitVec
  have completed : runsWith (optionalCpuEngine numberCpu) (base+175) tailPost 8 ⟨data,base+229⟩ := by
    apply put_number_final_response_exec (optionalCpuEngine numberCpu) number_scalar_executor
      data base (base+175) 0 tailPost code (by
        intro offset member
        have small : offset < 270 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        have different : offset ≠ 175 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 175 (by omega) (by decide) different)
      positive signed allWritten
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    refine ⟨⟨⟨memory.trans frame.memory,vectors.trans frame.vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩
    · simpa only [registers] using frame.stack
    · simpa only [registers] using frame.rbx
    · simpa only [registers] using frame.rbp
    · simpa only [registers] using frame.r12
    · simpa only [registers] using frame.r13
    · simpa only [registers] using frame.r14
    · simpa only [registers] using frame.r15
    · simpa only [registers] using frame.sentinel
    · rw [registers]
    · rw [registers]
    · simpa only [registers] using buffer
    · simpa only [registers] using source
    · simpa only [registers] using character
  have reached := number_cpu_block_world (base+175) tailPost 8 ⟨data,base+229⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken numberMachine _ _ _ ?_ reached
  rintro final ⟨position,facts,sameWorld⟩
  obtain ⟨finalFrame,index,count,finalBuffer,finalSource,finalCharacter⟩ := facts
  apply Or.inl
  refine ⟨position,?_,finalFrame,index,count,finalBuffer,finalSource,finalCharacter,?_,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact stdout
  · rw [sameWorld]
    exact stderr

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberFlushResources.failure
#print axioms Mochi.Machine.Mread.NumberFlushResources.finish
