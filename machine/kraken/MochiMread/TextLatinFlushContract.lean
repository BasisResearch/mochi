import MochiMread.TextLatinFlushResponses

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

structure TextLatinFlushResources (caller : MachineData) (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec readerPutTextBytes
  payloadRead : BytesAt caller.dmem (base+2118240).toBitVec payload.toList
  bound : payload.size≤65536
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

structure TextLatinWriteLoop (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+339
  frame : WordFrame caller state.cpu.data
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=1
  count : state.cpu.data.regs.rdx.toNat=remaining
  pointer : state.cpu.data.regs.rsi=UInt64.ofBitVec
    ((base+2118240).toBitVec+BitVec.ofNat 64 done)
  buffer : state.cpu.data.regs.r10=caller.regs.r10
  source : state.cpu.data.regs.r8=caller.regs.r8
  ending : state.cpu.data.regs.r9=caller.regs.r9
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- The native flush preserves RAM while preparing the byte body, or exits after an exact emitted prefix. -/
def TextLatinFlushResult (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+239 ∧ final.world.status=none ∧
    WordFrame caller final.cpu.data ∧ final.cpu.data.regs.rdx=0 ∧ final.cpu.data.regs.rcx=1 ∧
    final.cpu.data.regs.r10=caller.regs.r10 ∧ final.cpu.data.regs.r8=caller.regs.r8 ∧
    final.cpu.data.regs.r9=caller.regs.r9 ∧ final.cpu.data.regs.rdi=1 ∧
    final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)

theorem TextLatinFlushResources.failure (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray) (resources : TextLatinFlushResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (fits : sent≤payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually textMachine (TextLatinFlushResult caller base initial payload)
      ⟨⟨data,base+341⟩,⟨output,none⟩⟩ := by
  have rejected := text_latin_flush_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 376 (by decide))
  apply eventually_weaken textMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  apply Or.inr
  refine ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

end Mochi.Machine.Mread
