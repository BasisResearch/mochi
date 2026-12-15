import MochiMread.TextLatinLeading

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def textLatinExtendedMemory (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8) : DataMem :=
  Mem.storeInt
    (Mem.storeInt
      (Mem.storeInt mem ((base+2118240).toBitVec+length.toBitVec) 1
        (((0xC0 : UInt8) ||| (byte >>> 6)).toBitVec.toInt))
      (base+2118208).toBitVec 8 (length+2).toBitVec.toInt)
    ((base+2118240).toBitVec+(length+1).toBitVec) 1
    (((0x80 : UInt8) ||| (byte &&& 0x3F)).toBitVec.toInt)

theorem text_latin_next_count (length : UInt64) (room : length.toNat≤65534) :
    (length+1).toNat=length.toNat+1 ∧ (length+1).toNat<65536 := by
  have natural : (length+1).toNat=length.toNat+1 := by
    rw [UInt64.toNat_add]
    change (length.toNat+1)%2^64=length.toNat+1
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨natural,by omega⟩

/-- The original three-store order equals two preceding verified physical insertions. -/
theorem text_latin_extended_memory_eq (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (room : length.toNat≤65534) :
    textLatinExtendedMemory mem base length byte=
      textLatinAsciiMemory
        (textLatinAsciiMemory mem base length ((0xC0 : UInt8) ||| (byte >>> 6)))
        base (length+1) ((0x80 : UInt8) ||| (byte &&& 0x3F)) := by
  rw [text_latin_ascii_memory_eq mem base length _ (by omega)]
  simp only [textLatinAsciiMemory,putCharMemory,text_latin_count_address,text_latin_buffer_address]
  rw [text_word_store_overwrite]
  simp only [textLatinExtendedMemory,UInt64.add_assoc,show (1+1 : UInt64)=2 by rfl]

theorem text_latin_extended_append_old_step (mem : DataMem) (base : Int64) (length : UInt64)
    (pending : ByteArray) (byte : UInt8) (room : length.toNat≤65534)
    (size : pending.size=length.toNat) (extended : ¬byte<0x80)
    (readable : BytesAt mem (base+2118240).toBitVec pending.toList) :
    BytesAt (textLatinExtendedMemory mem base length byte) (base+2118240).toBitVec
      (textLatinStep pending byte).toList := by
  have next := text_latin_next_count length room
  have first := text_latin_ascii_append_array mem base length pending
    ((0xC0 : UInt8) ||| (byte >>> 6)) (by omega) size readable
  have nextSize : (pending.push ((0xC0 : UInt8) ||| (byte >>> 6))).size=(length+1).toNat := by
    rw [ByteArray.size_push,size,next.1]
  have second := text_latin_ascii_append_array
    (textLatinAsciiMemory mem base length ((0xC0 : UInt8) ||| (byte >>> 6)))
    base (length+1) (pending.push ((0xC0 : UInt8) ||| (byte >>> 6)))
    ((0x80 : UInt8) ||| (byte &&& 0x3F)) next.2 nextSize first
  rw [text_latin_extended_memory_eq _ _ _ _ room,text_latin_step_extended _ _ extended]
  exact second

theorem text_latin_extended_count_word (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (room : length.toNat≤65534) :
    Mem.loadInt (textLatinExtendedMemory mem base length byte) (base+2118208).toBitVec 8=
      some ((length.toNat+2 : Nat) : Int) := by
  have next := text_latin_next_count length room
  rw [text_latin_extended_memory_eq _ _ _ _ room]
  have stored := text_latin_ascii_count_word
    (textLatinAsciiMemory mem base length ((0xC0 : UInt8) ||| (byte >>> 6)))
    base (length+1) ((0x80 : UInt8) ||| (byte &&& 0x3F)) next.2
  simpa only [next.1,Nat.add_assoc,show 1+1=2 by rfl] using stored

theorem text_latin_extended_memory_frame (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (owned : BitVec 64 → Prop)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index) :
    ∀ address, owned address → (textLatinExtendedMemory mem base length byte).get? address=mem.get? address := by
  intro address member
  unfold textLatinExtendedMemory
  rw [Mem.get?_storeInt_of_ne _ _ _ 1 _ (by
    intro index inside
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using secondSeparate address member)]
  rw [Mem.get?_storeInt_of_ne _ _ _ 8 _ (countSeparate address member)]
  apply Mem.get?_storeInt_of_ne
  intro index inside
  have zero : index=0 := by omega
  subst index
  simpa only [BitVec.add_zero] using firstSeparate address member

end Mochi.Machine.Mread
