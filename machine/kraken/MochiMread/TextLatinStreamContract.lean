import MochiMread.TextLatinStreamTrace

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure TextLatinStreamResources (owned : BitVec 64 → Prop) (caller : MachineData)
    (base : Int64) (origin : UInt64) (bytes : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec readerPutTextBytes
  codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  source : BytesAt caller.dmem origin.toBitVec bytes.toList
  sourceOwned : ∀ index, index<bytes.size → owned (origin.toBitVec+BitVec.ofNat 64 index)
  sourceBound : bytes.size<2^64
  bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
    address≠(base+2118240).toBitVec+BitVec.ofNat 64 index
  countSeparate : ∀ address, owned address → ∀ index, index<8 →
    address≠(base+2118208).toBitVec+BitVec.ofNat 64 index
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[339,376] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

structure TextLatinCursor (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (origin : UInt64) (bytes : ByteArray) (index : Nat) (pending : ByteArray)
    (state : WorldState ProcessWorld) : Prop where
  frame : StringFrame owned caller state.cpu.data
  source : state.cpu.data.regs.r8=origin+UInt64.ofNat index
  ending : state.cpu.data.regs.r9=origin+UInt64.ofNat bytes.size
  buffer : state.cpu.data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec
  descriptor : state.cpu.data.regs.rdi=1
  pendingAt : BytesAt state.cpu.data.dmem (base+2118240).toBitVec pending.toList
  countWord : Mem.loadInt state.cpu.data.dmem (base+2118208).toBitVec 8=some (pending.size : Int)
  slots : TextLatinSlots state.cpu.data.dmem base
  bound : pending.size≤65536
  live : state.world.status=none

theorem TextLatinCursor.currentCode {owned : BitVec 64 → Prop} {caller : MachineData} {base : Int64}
    {origin : UInt64} {bytes pending : ByteArray} {index : Nat} {state : WorldState ProcessWorld}
    (cursor : TextLatinCursor owned caller base origin bytes index pending state)
    (resources : TextLatinStreamResources owned caller base origin bytes) :
    BytesAt state.cpu.data.dmem base.toBitVec readerPutTextBytes :=
  bytesAt_frame cursor.frame.memory resources.codeOwned resources.code

theorem TextLatinCursor.currentSource {owned : BitVec 64 → Prop} {caller : MachineData} {base : Int64}
    {origin : UInt64} {bytes pending : ByteArray} {index : Nat} {state : WorldState ProcessWorld}
    (cursor : TextLatinCursor owned caller base origin bytes index pending state)
    (resources : TextLatinStreamResources owned caller base origin bytes) :
    BytesAt state.cpu.data.dmem origin.toBitVec bytes.toList := by
  apply bytesAt_frame cursor.frame.memory ?_ resources.source
  intro offset inside
  exact resources.sourceOwned offset (by simpa only [Mochi.Impl.BA.length_toList] using inside)

theorem TextLatinCursor.currentByte {owned : BitVec 64 → Prop} {caller : MachineData} {base : Int64}
    {origin : UInt64} {bytes pending : ByteArray} {index : Nat} {state : WorldState ProcessWorld}
    (cursor : TextLatinCursor owned caller base origin bytes index pending state)
    (resources : TextLatinStreamResources owned caller base origin bytes) (inside : index<bytes.size) :
    Mem.loadInt state.cpu.data.dmem state.cpu.data.regs.r8.toBitVec 1=some (bytes[index].toNat : Int) := by
  rw [cursor.source]
  exact text_latin_source_byte state.cpu.data.dmem origin bytes index inside (cursor.currentSource resources)

theorem TextLatinCursor.next {owned : BitVec 64 → Prop} {caller : MachineData} {base : Int64}
    {origin : UInt64} {bytes pending nextPending : ByteArray} {index : Nat}
    {before after : WorldState ProcessWorld}
    (cursor : TextLatinCursor owned caller base origin bytes index pending before)
    (result : TextLatinOutputState owned before.cpu.data after.cpu.data base nextPending)
    (live : after.world.status=none) :
    TextLatinCursor owned caller base origin bytes (index+1) nextPending after := by
  refine ⟨cursor.frame.trans result.frame,?_,result.ending.trans cursor.ending,
    result.buffer.trans cursor.buffer,result.descriptor.trans cursor.descriptor,
    result.pendingAt,result.countWord,result.slots,result.bound,live⟩
  rw [result.source,cursor.source,text_latin_source_advance]

def TextLatinStreamResult (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (start : Nat) (pending : ByteArray)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+267 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ remaining : ByteArray, TextLatinCursor owned caller base origin bytes bytes.size remaining final ∧
      final.world.output.stdout.toList ++ remaining.toList=
        initial.stdout.toList ++ (textLatinFold bytes start pending).toList) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ rest : List UInt8, final.world.output.stdout.toList ++ rest=
      initial.stdout.toList ++ (textLatinFold bytes start pending).toList)

end Mochi.Machine.Mread
