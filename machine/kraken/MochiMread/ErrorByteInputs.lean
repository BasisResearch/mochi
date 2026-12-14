import MochiMread.ErrorStringCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Physical RAM before a fitting newline CALL, with its original mapped return slot. -/
structure ErrorByteInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerDie3Bytes
  helper : BytesAt data.dmem (base+Int64.ofInt (-128)).toBitVec putCharBytes
  payloadRead : BytesAt data.dmem (base+2121088).toBitVec payload.toList
  short : payload.size<65536
  helperOwned : ∀ i, i<putCharBytes.length →
    owned ((base+Int64.ofInt (-128)).toBitVec+BitVec.ofNat 64 i)
  countWord : Mem.loadInt data.dmem (base+2121056).toBitVec 8=some (payload.size : Int)
  byteSlot : ∃ old, Mem.loadInt data.dmem
    ((base+2121088).toBitVec+BitVec.ofNat 64 payload.size) 1=some old
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  callSeparate : ∀ p, owned p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  countDisjoint : ∀ p, owned p → ∀ i, i<8 → p≠(base+2121056).toBitVec+BitVec.ofNat 64 i
  byteDisjoint : ∀ p, owned p → p≠(base+2121088).toBitVec+BitVec.ofNat 64 payload.size
  countStackDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i≠(base+2121056).toBitVec+BitVec.ofNat 64 j
  bufferStackDisjoint : ∀ i, i<8 → ∀ j, j<65536 →
    data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i≠(base+2121088).toBitVec+BitVec.ofNat 64 j
  returnNonnegative : (base+64).toInt=((base+64).toBitVec.toNat : Int)
  outside : ∀ offset : Nat, offset ∈ [0,7,10,17,19,23,30,34,41] →
    (base+Int64.ofInt (-128))+Int64.ofNat offset≠base+64

/-- The exact physical pending buffer and caller frame after the real fitting byte CALL. -/
def ErrorByteResult (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (payload : ByteArray) (world : ProcessWorld) (final : WorldState ProcessWorld) : Prop :=
  final.cpu.pc=base+64 ∧ final.world=world ∧
    ByteReturn (ErrorFlushOwned owned data) (nearCallData data (base+64))
      (payload.size.toUInt64+1).toUInt8 final.cpu ∧
    final.cpu.data.zmms=data.zmms ∧
    Mem.loadInt final.cpu.data.dmem (base+2121056).toBitVec 8=some ((payload.size+1 : Nat) : Int) ∧
    BytesAt final.cpu.data.dmem (base+2121088).toBitVec (payload.push data.regs.rdi.toUInt8).toList

end Mochi.Machine.Mread
