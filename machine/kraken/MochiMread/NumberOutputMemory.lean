import MochiMread.NumberFailure
import MochiMread.PutCharAppend

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The two helper-relative buffer addresses select the same native global. -/
theorem put_number_buffer_address (base : Int64) :
    ((base+272)+2121216).toBitVec=(base+2121488).toBitVec := by
  rw [Int64.add_assoc,show (272+2121216 : Int64)=2121488 by decide]

/-- The two helper-relative count addresses select the same native global. -/
theorem put_number_count_address (base : Int64) :
    ((base+272)+2121184).toBitVec=(base+2121456).toBitVec := by
  rw [Int64.add_assoc,show (272+2121184 : Int64)=2121456 by decide]

/-- The existing buffered-character memory image has the exact emitted numeric globals. -/
theorem put_number_memory_eq (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8) :
    putCharMemory mem (base+272) length byte=
      Mem.storeInt
        (Mem.storeInt mem ((base+2121488).toBitVec+length.toBitVec) 1 byte.toBitVec.toInt)
        (base+2121456).toBitVec 8 (length+1).toBitVec.toInt := by
  simp only [putCharMemory,put_number_buffer_address,put_number_count_address]

/-- Every count-word byte is disjoint from a supported buffer slot. -/
theorem put_number_counter_disjoint (base : Int64) (index slot : Nat)
    (indexBound : index < 65536) (slotBound : slot < 8) :
    (base+2121456).toBitVec+BitVec.ofNat 64 slot ≠
      (base+2121488).toBitVec+BitVec.ofNat 64 index := by
  simpa only [put_number_buffer_address,put_number_count_address] using
    put_char_counter_disjoint (base+272) index slot indexBound slotBound

/-- The complete stored count is the natural successor without word wrap. -/
theorem put_number_count_word (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (shortBuffer : length.toNat < 65536) :
    Mem.loadInt (putCharMemory mem (base+272) length byte) (base+2121456).toBitVec 8=
      some ((length.toNat+1 : Nat) : Int) := by
  simpa only [put_number_count_address] using put_char_count_word mem (base+272) length byte shortBuffer

/-- The existing prefix and insertion proofs give the exact pending ByteArray.push. -/
theorem put_number_append_array (mem : DataMem) (base : Int64) (length : UInt64)
    (payload : ByteArray) (byte : UInt8) (shortBuffer : length.toNat < 65536)
    (size : payload.size=length.toNat)
    (readable : BytesAt mem (base+2121488).toBitVec payload.toList) :
    BytesAt (putCharMemory mem (base+272) length byte) (base+2121488).toBitVec
      (payload.push byte).toList := by
  have source : BytesAt mem ((base+272)+2121216).toBitVec payload.toList := by
    rw [put_number_buffer_address]
    exact readable
  simpa only [put_number_buffer_address] using
    put_char_append_array mem (base+272) length payload byte shortBuffer size source

/-- The two actual stores retain every selected disjoint RAM byte. -/
theorem put_number_memory_frame (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8)
    (owned : BitVec 64 → Prop)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121488).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index) :
    ∀ address, owned address →
      (putCharMemory mem (base+272) length byte).get? address=mem.get? address := by
  intro address member
  rw [put_number_memory_eq]
  rw [Mem.get?_storeInt_of_ne _ _ address 8 _ (countDisjoint address member)]
  apply Mem.get?_storeInt_of_ne
  intro index bounded
  have zero : index=0 := by omega
  subst index
  simpa only [BitVec.add_zero] using byteDisjoint address member

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_buffer_address
#print axioms Mochi.Machine.Mread.put_number_count_address
#print axioms Mochi.Machine.Mread.put_number_memory_eq
#print axioms Mochi.Machine.Mread.put_number_counter_disjoint
#print axioms Mochi.Machine.Mread.put_number_count_word
#print axioms Mochi.Machine.Mread.put_number_append_array
#print axioms Mochi.Machine.Mread.put_number_memory_frame
