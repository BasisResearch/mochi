import MochiMread.ChunkMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Original mapped source, immutable descriptor readability through counter overwrites and admitted output/advice boundaries. -/
structure PutSliceChunksResources (caller : MachineData) (base : Int64) (payload : ByteArray) (count : Nat) : Prop where
  code : BytesAt caller.dmem base.toBitVec readerPutSliceBytes
  payloadRead : BytesAt caller.dmem caller.regs.r8.toBitVec payload.toList
  sourceSeparate : ∀ index, index<payload.size → ∀ slot, slot<8 →
    caller.regs.r8.toBitVec+BitVec.ofNat 64 index≠(base+2119552).toBitVec+BitVec.ofNat 64 slot
  maps : ∀ value : Int,
    PutSliceAdviceMaps (Mem.storeInt caller.dmem (base+2119552).toBitVec 8 value) base count
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
    offset∈[509,593,653] → ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The actual outer-loop head retains original source bytes, caller fields and an exact emitted prefix. -/
structure PutSliceChunksLoop (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (done remaining : Nat) (counter : UInt64) (state : WorldState ProcessWorld) : Prop where
  atHead : state.cpu.pc=base+475
  memory : PutSliceChunkMemory caller.dmem state.cpu.data.dmem base
  vectors : state.cpu.data.zmms=caller.zmms
  stack : state.cpu.data.regs.rsp=caller.regs.rsp
  r14 : state.cpu.data.regs.r14=caller.regs.r14
  r15 : state.cpu.data.regs.r15=caller.regs.r15
  remainingCount : state.cpu.data.regs.r9.toNat=remaining
  pointer : state.cpu.data.regs.r8=UInt64.ofBitVec (caller.regs.r8.toBitVec+BitVec.ofNat 64 done)
  total : done+remaining=payload.size
  counterBound : counter.toNat≤262143
  counterWord : Mem.loadInt state.cpu.data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int)
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList++payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- All native chunks have been emitted and the real four-POP epilogue is next. -/
structure PutSliceChunksSuccess (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (final : WorldState ProcessWorld) : Prop where
  atReturn : final.cpu.pc=base+631
  memory : PutSliceChunkMemory caller.dmem final.cpu.data.dmem base
  vectors : final.cpu.data.zmms=caller.zmms
  stack : final.cpu.data.regs.rsp=caller.regs.rsp
  r14 : final.cpu.data.regs.r14=caller.regs.r14
  r15 : final.cpu.data.regs.r15=caller.regs.r15
  remaining : final.cpu.data.regs.r9=0
  pointer : final.cpu.data.regs.r8=UInt64.ofBitVec (caller.regs.r8.toBitVec+BitVec.ofNat 64 payload.size)
  counterWord : ∃ counter : UInt64, counter.toNat≤262143 ∧
    Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int)
  live : final.world.status=none
  stdout : final.world.output.stdout.toList=initial.stdout.toList++payload.toList
  stderr : final.world.output.stderr=initial.stderr

/-- Complete direct chunk output or the precise logical source prefix retained by native exit3. -/
def PutSliceChunksResult (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (final : WorldState ProcessWorld) : Prop :=
  PutSliceChunksSuccess caller base initial payload final ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList++payload.toList.take sent)

end Mochi.Machine.Mread
