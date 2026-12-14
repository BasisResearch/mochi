import MochiMread.NumberInsertWorld
import MochiMread.NumberMappedBuffer
import MochiMread.NumberReverseSource
import MochiMread.NumberWriteLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Stable code, selected RAM and kernel admission for the actual numeric output loop. -/
structure NumberOutputResources (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64) : Prop where
  code : BytesAt caller.dmem base.toBitVec putNumberBytes
  codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  byteDisjoint : ∀ address, owned address → ∀ index, index < 65536 →
    address ≠ (base+2121488).toBitVec+BitVec.ofNat 64 index
  countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
    address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [227,266] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The descending scratch source, output mapping and retained caller frame between insertions. -/
structure NumberBufferCore (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (text : List UInt8) (data : MachineData) : Prop where
  frame : StringFrame owned caller data
  mapped : ∀ index, index < 65536 → ∃ old : UInt8,
    data.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=some old
  bufferRegister : data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec
  source : ReverseBytesAt data.dmem data.regs.r8.toBitVec text
  sourceOwned : ∀ index, index < text.length → owned (data.regs.r8.toBitVec-BitVec.ofNat 64 index)
  position : data.regs.r8.toBitVec=data.regs.r10.toBitVec+BitVec.ofNat 64 text.length
  sentinel : data.regs.r10=caller.regs.r10
  bounded : text.length ≤ 20

/-- The exact pending ByteArray and count word represented at a numeric source iteration. -/
structure NumberBufferInput (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (text : List UInt8) (payload : ByteArray) (data : MachineData) : Prop extends
    NumberBufferCore owned caller base text data where
  bufferBytes : BytesAt data.dmem (base+2121488).toBitVec payload.toList
  countWord : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some (payload.size : Int)
  countRegister : data.regs.rdx.toNat=payload.size
  capacity : payload.size ≤ 65536

/-- Read-only arithmetic and write retries retain every stable source and mapping resource. -/
theorem NumberBufferCore.readOnly {owned caller base text before after}
    (input : NumberBufferCore owned caller base text before) (frame : WordFrame before after)
    (source : after.regs.r8=before.regs.r8) (sentinel : after.regs.r10=before.regs.r10) :
    NumberBufferCore owned caller base text after := by
  refine ⟨input.frame.readOnly frame,?_,?_,?_,?_,?_,?_,input.bounded⟩
  · simpa only [frame.memory] using input.mapped
  · exact frame.rbx.trans input.bufferRegister
  · simpa only [frame.memory,source] using input.source
  · simpa only [source] using input.sourceOwned
  · simpa only [source,sentinel] using input.position
  · exact sentinel.trans input.sentinel

/-- Read-only blocks retaining the live pending count preserve its complete buffer interpretation. -/
theorem NumberBufferInput.readOnly {owned caller base text payload before after}
    (input : NumberBufferInput owned caller base text payload before) (frame : WordFrame before after)
    (source : after.regs.r8=before.regs.r8) (sentinel : after.regs.r10=before.regs.r10)
    (count : after.regs.rdx=before.regs.rdx) :
    NumberBufferInput owned caller base text payload after := by
  refine ⟨input.toNumberBufferCore.readOnly frame source sentinel,?_,?_,?_,input.capacity⟩
  · simpa only [frame.memory] using input.bufferBytes
  · simpa only [frame.memory] using input.countWord
  · simpa only [count] using input.countRegister

/-- Every stable code byte remains loaded at the next concrete instruction. -/
theorem NumberOutputResources.currentCode {owned caller base text data}
    (resources : NumberOutputResources owned caller base)
    (input : NumberBufferCore owned caller base text data) :
    BytesAt data.dmem base.toBitVec putNumberBytes :=
  bytesAt_frame input.frame.memory resources.codeOwned resources.code

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberBufferCore.readOnly
#print axioms Mochi.Machine.Mread.NumberBufferInput.readOnly
#print axioms Mochi.Machine.Mread.NumberOutputResources.currentCode
