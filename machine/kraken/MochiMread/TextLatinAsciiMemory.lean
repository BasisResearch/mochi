import MochiMread.TextStoreOrder
import MochiMread.PutCharAppend

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def textLatinAsciiMemory (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8) : DataMem :=
  Mem.storeInt
    (Mem.storeInt mem (base+2118208).toBitVec 8 (length+1).toBitVec.toInt)
    ((base+2118240).toBitVec+length.toBitVec) 1 byte.toBitVec.toInt

theorem text_latin_count_address (base : Int64) :
    ((base+Int64.ofInt (-2976))+2121184).toBitVec=(base+2118208).toBitVec := by
  rw [Int64.add_assoc,show (Int64.ofInt (-2976)+2121184 : Int64)=2118208 by decide]

theorem text_latin_buffer_address (base : Int64) :
    ((base+Int64.ofInt (-2976))+2121216).toBitVec=(base+2118240).toBitVec := by
  rw [Int64.add_assoc,show (Int64.ofInt (-2976)+2121216 : Int64)=2118240 by decide]

theorem text_latin_counter_disjoint (base : Int64) (index slot : Nat)
    (indexBound : index<65536) (slotBound : slot<8) :
    (base+2118208).toBitVec+BitVec.ofNat 64 slot≠
      (base+2118240).toBitVec+BitVec.ofNat 64 index := by
  simpa only [text_latin_count_address,text_latin_buffer_address] using
    put_char_counter_disjoint (base+Int64.ofInt (-2976)) index slot indexBound slotBound

/-- Equality to the preceding physical insertion model retains its existing buffer proofs. -/
theorem text_latin_ascii_memory_eq (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (shortBuffer : length.toNat<65536) :
    textLatinAsciiMemory mem base length byte=putCharMemory mem (base+Int64.ofInt (-2976)) length byte := by
  simp only [textLatinAsciiMemory,putCharMemory,text_latin_count_address,text_latin_buffer_address]
  apply text_byte_word_store_commute
  intro index inside
  have word : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
  rw [word]
  exact (text_latin_counter_disjoint base length.toNat index shortBuffer inside).symm

theorem text_latin_ascii_count_word (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (shortBuffer : length.toNat<65536) :
    Mem.loadInt (textLatinAsciiMemory mem base length byte) (base+2118208).toBitVec 8=
      some ((length.toNat+1 : Nat) : Int) := by
  rw [text_latin_ascii_memory_eq _ _ _ _ shortBuffer]
  simpa only [text_latin_count_address] using
    put_char_count_word mem (base+Int64.ofInt (-2976)) length byte shortBuffer

theorem text_latin_ascii_append_array (mem : DataMem) (base : Int64) (length : UInt64)
    (pending : ByteArray) (byte : UInt8) (shortBuffer : length.toNat<65536)
    (size : pending.size=length.toNat)
    (readable : BytesAt mem (base+2118240).toBitVec pending.toList) :
    BytesAt (textLatinAsciiMemory mem base length byte) (base+2118240).toBitVec (pending.push byte).toList := by
  rw [text_latin_ascii_memory_eq _ _ _ _ shortBuffer]
  have original : BytesAt mem ((base+Int64.ofInt (-2976))+2121216).toBitVec pending.toList := by
    rw [text_latin_buffer_address]
    exact readable
  simpa only [text_latin_buffer_address] using
    put_char_append_array mem (base+Int64.ofInt (-2976)) length pending byte shortBuffer size original

theorem text_latin_ascii_memory_frame (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (owned : BitVec 64 → Prop)
    (byteSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index) :
    ∀ address, owned address → (textLatinAsciiMemory mem base length byte).get? address=mem.get? address := by
  intro address member
  unfold textLatinAsciiMemory
  rw [Mem.get?_storeInt_of_ne _ _ _ 1 _ (by
    intro index inside
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using byteSeparate address member)]
  exact Mem.get?_storeInt_of_ne _ _ _ 8 _ (countSeparate address member)

theorem text_latin_ascii_append_old_step (mem : DataMem) (base : Int64) (length : UInt64)
    (pending : ByteArray) (byte : UInt8) (shortBuffer : length.toNat<65536)
    (size : pending.size=length.toNat) (ascii : byte<0x80)
    (readable : BytesAt mem (base+2118240).toBitVec pending.toList) :
    BytesAt (textLatinAsciiMemory mem base length byte) (base+2118240).toBitVec
      (textLatinStep pending byte).toList := by
  rw [text_latin_step_ascii _ _ ascii]
  exact text_latin_ascii_append_array mem base length pending byte shortBuffer size readable

end Mochi.Machine.Mread
