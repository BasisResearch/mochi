import MochiMread.ChunkOutputFailure
import MochiMread.PutSliceFlushCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- The selected mapped fragment and admitted native write and failure-exit boundaries. -/
structure PutSliceChunkOutputResources (caller : MachineData) (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec readerPutSliceBytes
  payloadRead : BytesAt caller.dmem caller.regs.rsi.toBitVec payload.toList
  bounded : payload.size≤262144
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[509,653] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The exact per-chunk syscall boundary, decreasing remaining count and observed source prefix. -/
structure PutSliceChunkOutputLoop (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+509
  frame : WordFrame caller state.cpu.data
  r8 : state.cpu.data.regs.r8=caller.regs.r8
  r9 : state.cpu.data.regs.r9=caller.regs.r9
  remainingCount : state.cpu.data.regs.r10.toNat=remaining
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=1
  count : state.cpu.data.regs.rdx.toNat=remaining
  pointer : state.cpu.data.regs.rsi=UInt64.ofBitVec
    (caller.regs.rsi.toBitVec+BitVec.ofNat 64 done)
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList++payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- Per-chunk output reaches the actual counter update with original RAM and live outer-loop arguments. -/
structure PutSliceChunkOutputSuccess (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (final : WorldState ProcessWorld) : Prop where
  atContinuation : final.cpu.pc=base+524
  live : final.world.status=none
  stdout : final.world.output.stdout.toList=initial.stdout.toList++payload.toList
  stderr : final.world.output.stderr=initial.stderr
  frame : WordFrame caller final.cpu.data
  r8 : final.cpu.data.regs.r8=caller.regs.r8
  r9 : final.cpu.data.regs.r9=caller.regs.r9
  remaining : final.cpu.data.regs.r10=0
  pointer : final.cpu.data.regs.rsi=UInt64.ofBitVec
    (caller.regs.rsi.toBitVec+BitVec.ofNat 64 payload.size)
  descriptor : final.cpu.data.regs.rdi=1

/-- The complete fragment is emitted or native exit3 retains exactly the observed prefix. -/
def PutSliceChunkOutputResult (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (final : WorldState ProcessWorld) : Prop :=
  PutSliceChunkOutputSuccess caller initial payload base final ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList++payload.toList.take sent)

/-- Zero and negative replies follow the exact native status-three exit without adding output. -/
theorem put_slice_chunk_output_failure_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkOutputResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (fits : sent≤payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList++payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually wideOutputMachine (PutSliceChunkOutputResult caller initial payload base)
      ⟨⟨data,base+511⟩,⟨output,none⟩⟩ := by
  have rejected := put_slice_chunk_wide_output_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 653 (by decide))
  apply eventually_weaken wideOutputMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  refine Or.inr ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

end Mochi.Machine.Mread
