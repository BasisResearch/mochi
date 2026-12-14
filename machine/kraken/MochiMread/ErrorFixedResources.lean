import MochiMread.ErrorStringWrite

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The first flush retains the selected caller bytes and every mapped diagnostic-buffer byte. -/
def ErrorBufferOwned (owned : BitVec 64 → Prop) (base : Int64) (address : BitVec 64) : Prop :=
  owned address ∨ ∃ i : Nat, i<65536 ∧ address=(base+2121088).toBitVec+BitVec.ofNat 64 i

/-- Physical inputs for the fixed-string diagnostic immediately after its native prologue. -/
structure ErrorFixedInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) : Prop where
  flush : ErrorFlushInputs (ErrorBufferOwned owned base) data base payload
  codeOwned : ∀ i, i<readerDie3Bytes.length → owned (base.toBitVec+BitVec.ofNat 64 i)
  stringHelper : BytesAt data.dmem (base+Int64.ofInt (-560)).toBitVec putStringBytes
  stringHelperOwned : ∀ i, i<putStringBytes.length →
    owned ((base+Int64.ofInt (-560)).toBitVec+BitVec.ofNat 64 i)
  source : BytesAt data.dmem data.regs.r8.toBitVec (text++[0])
  sourceOwned : ∀ i, i<(text++[0]).length → owned (data.regs.r8.toBitVec+BitVec.ofNat 64 i)
  mapped : ∀ i, i<65536 → ∃ byte : UInt8,
    data.dmem.get? ((base+2121088).toBitVec+BitVec.ofNat 64 i)=some byte
  bufferDisjoint : ∀ p, owned p → ∀ i, i<65536 → p≠(base+2121088).toBitVec+BitVec.ofNat 64 i
  stringReturnNonnegative : (base+28).toInt=((base+28).toBitVec.toNat : Int)
  stringOutside : ∀ offset : Nat, offset<148 →
    (base+Int64.ofInt (-560))+Int64.ofNat offset≠base+28
  stringAdmission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [99,144] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,(base+Int64.ofInt (-560))+Int64.ofNat offset⟩ ∧
      input.pending=output ∧ Admitted input
  byteHelper : BytesAt data.dmem (base+Int64.ofInt (-128)).toBitVec putCharBytes
  byteHelperOwned : ∀ i, i<putCharBytes.length →
    owned ((base+Int64.ofInt (-128)).toBitVec+BitVec.ofNat 64 i)
  nonzero : ∀ byte, byte ∈ text → byte≠0
  short : text.length<65536
  second : data.regs.r12=0
  third : data.regs.rbx=0
  byteReturnNonnegative : (base+64).toInt=((base+64).toBitVec.toNat : Int)
  byteOutside : ∀ offset : Nat, offset ∈ [0,7,10,17,19,23,30,34,41] →
    (base+Int64.ofInt (-128))+Int64.ofNat offset≠base+64
  writeAdmission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [109,131,148] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

end Mochi.Machine.Mread
