import MochiMread.NumberDigitCompute
import MochiMread.StringSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The exact one-byte scratch-array update of the emitted digit store. -/
def numberDigitMemory (mem : DataMem) (address : BitVec 64) (byte : UInt8) : DataMem :=
  Mem.storeInt mem address 1 byte.toBitVec.toInt

/-- The scratch store supplies precisely its ASCII byte. -/
theorem number_digit_stored_byte (mem : DataMem) (address : BitVec 64) (byte : UInt8) :
    (numberDigitMemory mem address byte).get? address=some byte := by
  have stored := stored_byte mem address 1 0 byte.toBitVec.toInt (by decide) (by decide)
  simpa [numberDigitMemory,byte_toBytes] using stored

/-- Every selected RAM byte outside the scratch store retains its old value. -/
theorem number_digit_memory_frame (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (owned : BitVec 64 → Prop) (separate : ∀ slot, owned slot → slot ≠ address) :
    ∀ slot, owned slot → (numberDigitMemory mem address byte).get? slot=mem.get? slot := by
  intro slot member
  apply Mem.get?_storeInt_of_ne
  intro index bounded
  have zero : index=0 := by omega
  subst index
  simpa only [BitVec.add_zero] using separate slot member

/-- Earlier scratch digits remain loaded after appending one actual byte. -/
theorem number_digit_append (mem : DataMem) (address : BitVec 64) (bytes : List UInt8)
    (byte : UInt8) (bounded : bytes.length < 20) (loaded : BytesAt mem address bytes) :
    BytesAt (numberDigitMemory mem (address+BitVec.ofNat 64 bytes.length) byte)
      address (bytes++[byte]) := by
  intro index inside
  by_cases earlier : index < bytes.length
  · rw [number_digit_memory_frame mem (address+BitVec.ofNat 64 bytes.length) byte
      (fun slot => slot=address+BitVec.ofNat 64 index) (by
        intro slot same
        rw [same]
        exact offset_address_ne address index bytes.length (by omega) (by omega) (by omega))
      (address+BitVec.ofNat 64 index) rfl]
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left earlier] using loaded index earlier
  · have last : index=bytes.length := by
      simp only [List.length_append,List.length_singleton] at inside
      omega
    subst index
    have value : (bytes++[byte])[bytes.length]! =byte := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
    rw [value]
    exact number_digit_stored_byte mem (address+BitVec.ofNat 64 bytes.length) byte

/-- A mapped scratch array stays mapped after each supported digit write. -/
theorem number_digit_scratch_mapped (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (index : Nat) (bounded : index < 20)
    (mapped : ∀ slot, slot < 20 → ∃ value, mem.get? (address+BitVec.ofNat 64 slot)=some value) :
    ∀ slot, slot < 20 → ∃ value,
      (numberDigitMemory mem (address+BitVec.ofNat 64 index) byte).get?
        (address+BitVec.ofNat 64 slot)=some value := by
  intro slot inside
  by_cases same : slot=index
  · subst slot
    exact ⟨byte,number_digit_stored_byte mem (address+BitVec.ofNat 64 index) byte⟩
  · rw [number_digit_memory_frame mem (address+BitVec.ofNat 64 index) byte
      (fun pointer => pointer=address+BitVec.ofNat 64 slot) (by
        intro pointer equal
        rw [equal]
        exact offset_address_ne address slot index (by omega) (by omega) same)
      (address+BitVec.ofNat 64 slot) rfl]
    exact mapped slot inside

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_digit_stored_byte
#print axioms Mochi.Machine.Mread.number_digit_memory_frame
#print axioms Mochi.Machine.Mread.number_digit_append
#print axioms Mochi.Machine.Mread.number_digit_scratch_mapped
