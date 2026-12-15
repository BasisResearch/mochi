import MochiMread.TextLatinFlushComplete
import MochiMmap.MemoryReadable

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def TextLatinSlots (mem : DataMem) (base : Int64) : Prop :=
  ∀ index : Nat, index<65536 →
    ∃ old : Int, Mem.loadInt mem ((base+2118240).toBitVec+BitVec.ofNat 64 index) 1=some old

theorem text_latin_slots_store (mem : DataMem) (base : Int64) (target : BitVec 64)
    (width : Nat) (value : Int) (slots : TextLatinSlots mem base) :
    TextLatinSlots (Mem.storeInt mem target width value) base := by
  intro index inside
  obtain ⟨old,readable⟩ := slots index inside
  exact store_int_readable_word mem target ((base+2118240).toBitVec+BitVec.ofNat 64 index)
    width 1 value old readable

theorem text_latin_ascii_slots (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8)
    (slots : TextLatinSlots mem base) : TextLatinSlots (textLatinAsciiMemory mem base length byte) base := by
  unfold textLatinAsciiMemory
  apply text_latin_slots_store
  apply text_latin_slots_store
  exact slots

theorem text_latin_extended_slots (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8)
    (slots : TextLatinSlots mem base) : TextLatinSlots (textLatinExtendedMemory mem base length byte) base := by
  unfold textLatinExtendedMemory
  apply text_latin_slots_store
  apply text_latin_slots_store
  apply text_latin_slots_store
  exact slots

theorem TextLatinByteResult.slots {owned : BitVec 64 → Prop} {data current : MachineData}
    {base : Int64} {length : UInt64} {pending : ByteArray} {byte : UInt8}
    (result : TextLatinByteResult owned data base length pending byte current)
    (slots : TextLatinSlots data.dmem base) : TextLatinSlots current.dmem base := by
  rw [result.1]
  split
  · exact text_latin_ascii_slots data.dmem base length byte slots
  · exact text_latin_extended_slots data.dmem base length byte slots

end Mochi.Machine.Mread
