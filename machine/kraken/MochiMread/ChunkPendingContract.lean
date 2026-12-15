import MochiMread.WideOutputAgreement
import MochiMread.ChunkLargePendingFailure
import MochiMread.PutSliceFlushCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- The actual pending buffer and existing Linux model premises for the pending-buffer write loop. -/
structure PutSliceChunkWidePendingResources (caller : MachineData) (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec readerPutSliceBytes
  payloadRead : BytesAt caller.dmem (base+2119808).toBitVec payload.toList
  bounded : payload.size≤65536
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[95,117] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The exact pending-buffer syscall position, retained copy arguments and emitted prefix. -/
structure PutSliceChunkWidePendingLoop (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+95
  frame : WordFrame caller state.cpu.data
  r8 : state.cpu.data.regs.r8=caller.regs.r8
  r9 : state.cpu.data.regs.r9=caller.regs.r9
  r10 : state.cpu.data.regs.r10=caller.regs.r10
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=1
  count : state.cpu.data.regs.rdx.toNat=remaining
  pointer : state.cpu.data.regs.rsi=UInt64.ofBitVec
    ((base+2119808).toBitVec+BitVec.ofNat 64 done)
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- Successful pending-buffer flushing retains ordinary RAM and the arguments needed by the remaining copy. -/
structure PutSliceChunkWidePendingSuccess (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (final : WorldState ProcessWorld) : Prop where
  atContinuation : final.cpu.pc=base+464
  live : final.world.status=none
  stdout : final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList
  stderr : final.world.output.stderr=initial.stderr
  frame : WordFrame caller final.cpu.data
  r8 : final.cpu.data.regs.r8=caller.regs.r8
  r9 : final.cpu.data.regs.r9=caller.regs.r9
  r10 : final.cpu.data.regs.r10=caller.regs.r10
  count : final.cpu.data.regs.rdx=0
  pointer : final.cpu.data.regs.rsi=UInt64.ofBitVec
    ((base+2119808).toBitVec+BitVec.ofNat 64 payload.size)
  descriptor : final.cpu.data.regs.rdi=1

/-- The pending-buffer flush either reaches the actual copy continuation or exits with its exact output prefix. -/
def PutSliceChunkWidePendingResult (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (final : WorldState ProcessWorld) : Prop :=
  PutSliceChunkWidePendingSuccess caller initial payload base final ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)

/-- An pending-buffer I/O failure retains exactly the prefix already observed before the failing reply. -/
theorem put_slice_chunk_wide_pending_failure_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkWidePendingResources caller base payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (fits : sent≤payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually wideOutputMachine (PutSliceChunkWidePendingResult caller initial payload base)
      ⟨⟨data,base+97⟩,⟨output,none⟩⟩ := by
  have rejected := put_slice_chunk_wide_large_pending_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 117 (by decide))
  apply eventually_weaken wideOutputMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  refine Or.inr ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

end Mochi.Machine.Mread
