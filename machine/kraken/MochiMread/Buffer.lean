import MochiMread.WordSpec
import MochiMmap.ConstructorFrames

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap

/-- The raw reader's two-word map structure and stable file bytes. -/
structure MappedBuffer (mem : DataMem) (object payload : UInt64) (bytes : ByteArray) : Prop where
  lengthBound : bytes.size < 2^63
  pointerWord : Mem.loadInt mem object.toBitVec 8=some (payload.toNat : Int)
  sizeWord : Mem.loadInt mem (object.toBitVec+8#64) 8=some (bytes.size : Int)
  byte : ∀ index, index < bytes.size →
    Mem.loadInt mem (payload.toBitVec+BitVec.ofNat 64 index) 1=
      some ((bytes[index]?.getD 0).toNat : Int)

/-- Retaining the struct and payload preserves its physical mapped-file relation. -/
theorem MappedBuffer.frame {before after : DataMem} {object payload : UInt64} {bytes : ByteArray}
    (mapped : MappedBuffer before object payload bytes)
    (structureBytes : ∀ index, index < 16 → after.get? (object.toBitVec+BitVec.ofNat 64 index)=
      before.get? (object.toBitVec+BitVec.ofNat 64 index))
    (payloadBytes : ∀ index, index < bytes.size → after.get? (payload.toBitVec+BitVec.ofNat 64 index)=
      before.get? (payload.toBitVec+BitVec.ofNat 64 index)) :
    MappedBuffer after object payload bytes := by
  refine ⟨mapped.lengthBound,?_,?_,?_⟩
  · have retained := loadInt_window_frame before after object.toBitVec 16 0 8 structureBytes (by decide)
    simp only [BitVec.add_zero] at retained
    exact retained.trans mapped.pointerWord
  · exact (loadInt_window_frame before after object.toBitVec 16 8 8 structureBytes (by decide)).trans mapped.sizeWord
  · intro index bounded
    exact (loadInt_window_frame before after payload.toBitVec bytes.size index 1 payloadBytes (by omega)).trans
      (mapped.byte index bounded)

/-- A valid raw mapping supplies every physical byte needed by the word helper. -/
theorem MappedBuffer.read_word (d : MachineData) (object payload : UInt64) (bytes : ByteArray)
    (mapped : MappedBuffer d.dmem object payload bytes)
    (argument : d.regs.rdi=payload) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readWordBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (bounded : d.regs.rsi.toNat+8 ≤ bytes.size)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat).toUInt64) 2 ⟨d,base⟩ := by
  refine read_word_refines bytes d base stop code outside bounded ?_ returnWord
  intro index member
  have retained := mapped.byte (d.regs.rsi.toNat+index) (by omega)
  have indexWord : BitVec.ofNat 64 d.regs.rsi.toNat=d.regs.rsi.toBitVec :=
    BitVec.ofNat_toNat 64 d.regs.rsi.toBitVec
  simpa only [argument,BitVec.ofNat_add,indexWord,BitVec.add_assoc] using retained

end Mochi.Machine.Mread
