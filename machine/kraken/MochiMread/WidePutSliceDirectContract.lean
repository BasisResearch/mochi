import MochiMread.WideOutputAgreement
import MochiMread.WidePutSliceLargeDirectFailure

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Physical mapped-source bytes and the existing Linux write/exit model premises. -/
structure PutSliceWideDirectResources (caller : MachineData) (base : Int64)
    (source : UInt64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec readerPutSliceBytes
  payloadRead : BytesAt caller.dmem source.toBitVec payload.toList
  bounded : payload.size≤262143
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[793,828] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The actual direct-write syscall boundary and its exact source cursor and emitted prefix. -/
structure PutSliceWideDirectLoop (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+793
  frame : WordFrame caller state.cpu.data
  r10 : state.cpu.data.regs.r10=caller.regs.r10
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=1
  remainingCount : state.cpu.data.regs.r9.toNat=remaining
  cursor : state.cpu.data.regs.r8=UInt64.ofBitVec (source.toBitVec+BitVec.ofNat 64 done)
  count : state.cpu.data.regs.rdx=state.cpu.data.regs.r9
  pointer : state.cpu.data.regs.rsi=state.cpu.data.regs.r8
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- Successful direct output reaches the actual shared epilogue with an exhausted source cursor. -/
structure PutSliceWideDirectSuccess (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (final : WorldState ProcessWorld) : Prop where
  atContinuation : final.cpu.pc=base+631
  live : final.world.status=none
  stdout : final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList
  stderr : final.world.output.stderr=initial.stderr
  frame : WordFrame caller final.cpu.data
  r10 : final.cpu.data.regs.r10=caller.regs.r10
  remaining : final.cpu.data.regs.r9=0
  cursor : final.cpu.data.regs.r8=UInt64.ofBitVec (source.toBitVec+BitVec.ofNat 64 payload.size)
  descriptor : final.cpu.data.regs.rdi=1

/-- The direct write reaches its native epilogue or exits after exactly the observed source prefix. -/
def PutSliceWideDirectResult (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (final : WorldState ProcessWorld) : Prop :=
  PutSliceWideDirectSuccess caller initial source payload base final ∨
    (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
      ∃ sent, sent≤payload.size ∧
        final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)

/-- Zero and negative direct-write replies follow the actual native status-three exit. -/
theorem put_slice_wide_direct_failure_world (caller : MachineData) (initial : OutputWorld)
    (source : UInt64) (payload : ByteArray) (base : Int64)
    (resources : PutSliceWideDirectResources caller base source payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat)
    (fits : sent≤payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually wideOutputMachine (PutSliceWideDirectResult caller initial source payload base)
      ⟨⟨data,base+795⟩,⟨output,none⟩⟩ := by
  have rejected := put_slice_wide_large_direct_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 828 (by decide))
  apply eventually_weaken wideOutputMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  refine Or.inr ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

end Mochi.Machine.Mread
