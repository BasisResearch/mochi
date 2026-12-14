import MochiMread.NumberReturn
import MochiMread.NumberOutputSetup

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- The eight-byte callee-saved slot written by the real PUSH. -/
def numberSavedSlot (caller : MachineData) : BitVec 64 := caller.regs.rsp.toBitVec-8#64

/-- The actual twenty-byte digit array begins thirty-two bytes below the pushed stack pointer. -/
def numberScratch (caller : MachineData) : BitVec 64 := numberSavedSlot caller-32#64

/-- Ordinary initial RAM, separated stage permissions and Linux admission for the complete native helper. -/
structure NumberNativeResources (callerOwned generationOwned outputOwned : BitVec 64 → Prop)
    (caller : MachineData) (base stop : Int64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec putNumberBytes
  codeOwned : ∀ index, index < putNumberBytes.length → callerOwned (base.toBitVec+BitVec.ofNat 64 index)
  protectedGeneration : ∀ address, callerOwned address → generationOwned address
  protectedOutput : ∀ address, callerOwned address → outputOwned address
  protectedSaveDisjoint : ∀ address, callerOwned address → ∀ index, index < 8 →
    address ≠ numberSavedSlot caller+BitVec.ofNat 64 index
  savedGeneration : ∀ index, index < 8 → generationOwned (numberSavedSlot caller+BitVec.ofNat 64 index)
  savedOutput : ∀ index, index < 8 → outputOwned (numberSavedSlot caller+BitVec.ofNat 64 index)
  scratchOutput : ∀ index, index < 20 → outputOwned (numberScratch caller+BitVec.ofNat 64 index)
  generationSeparate : ∀ address, generationOwned address → ∀ index, index < 20 →
    address ≠ numberScratch caller+BitVec.ofNat 64 index
  bufferGeneration : ∀ index, index < 65536 →
    generationOwned ((base+2121488).toBitVec+BitVec.ofNat 64 index)
  countGeneration : ∀ index, index < 8 →
    generationOwned ((base+2121456).toBitVec+BitVec.ofNat 64 index)
  outputByteDisjoint : ∀ address, outputOwned address → ∀ index, index < 65536 →
    address ≠ (base+2121488).toBitVec+BitVec.ofNat 64 index
  outputCountDisjoint : ∀ address, outputOwned address → ∀ index, index < 8 →
    address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index
  savedMapped : ∃ old : Int, Mem.loadInt caller.dmem (numberSavedSlot caller) 8=some old
  scratchMapped : ∀ index, index < 20 → ∃ byte,
    caller.dmem.get? (numberScratch caller+BitVec.ofNat 64 index)=some byte
  bufferMapped : ∀ index, index < 65536 → ∃ byte,
    caller.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=some byte
  bufferBytes : BytesAt caller.dmem (base+2121488).toBitVec payload.toList
  countWord : Mem.loadInt caller.dmem (base+2121456).toBitVec 8=some (payload.size : Int)
  capacity : payload.size ≤ 65536
  returnWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some stop.toInt
  returnOwned : ∀ index, index < 8 → callerOwned (caller.regs.rsp.toBitVec+BitVec.ofNat 64 index)
  returnOutside : base+195 ≠ stop ∧ base+196 ≠ stop
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [227,266] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The complete concrete entry state after the real PUSH, XOR, LEA and alignment instructions. -/
structure NumberEntered (caller data : MachineData) : Prop where
  memory : data.dmem=Mem.storeInt caller.dmem (numberSavedSlot caller) 8 caller.regs.rbx.toBitVec.toInt
  vectors : data.zmms=caller.zmms
  registers : data.regs=
    { caller.regs with
      rsp := caller.regs.rsp-8
      r9 := 14757395258967641293
      rsi := 0
      r8 := (caller.regs.rsp-8)-32 }

end Mochi.Machine.Mread
