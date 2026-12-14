import MochiMread.PutCharShort

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The byte slot lies after every byte of the count word. -/
theorem put_char_counter_disjoint (base : Int64) (index slot : Nat)
    (indexBound : index < 65536) (slotBound : slot < 8) :
    (base+2121184).toBitVec+BitVec.ofNat 64 slot ≠
      (base+2121216).toBitVec+BitVec.ofNat 64 index := by
  have address : (base+2121184).toBitVec+BitVec.ofNat 64 (32+index)=
      (base+2121216).toBitVec+BitVec.ofNat 64 index := by
    have sum : 2121184#64+32#64=2121216#64 := rfl
    have equality := congrArg (fun value : BitVec 64 => base.toBitVec+(value+BitVec.ofNat 64 index)) sum
    simpa only [Int64.toBitVec_add,show (2121184 : Int64).toBitVec=2121184#64 by rfl,
      show (2121216 : Int64).toBitVec=2121216#64 by rfl,BitVec.ofNat_add,
      show BitVec.ofNat 64 32=32#64 by rfl,BitVec.add_assoc] using equality
  rw [←address]
  exact offset_address_ne _ slot (32+index) (by omega) (by omega) (by omega)

/-- The exact two-store memory image of the nonfull output buffer. -/
def putCharMemory (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8) : DataMem :=
  Mem.storeInt
    (Mem.storeInt mem ((base+2121216).toBitVec+length.toBitVec) 1 byte.toBitVec.toInt)
    (base+2121184).toBitVec 8 (length+1).toBitVec.toInt

/-- Both stores preserve every earlier buffered byte. -/
theorem put_char_prefix_byte (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (index : Nat) (shortBuffer : length.toNat < 65536) (inside : index < length.toNat) :
    (putCharMemory mem base length byte).get? ((base+2121216).toBitVec+BitVec.ofNat 64 index)=
      mem.get? ((base+2121216).toBitVec+BitVec.ofNat 64 index) := by
  unfold putCharMemory
  rw [Mem.get?_storeInt_of_ne _ _ _ 8 _ (by
    intro slot bounded
    exact (put_char_counter_disjoint base index slot (by omega) bounded).symm)]
  apply Mem.get?_storeInt_of_ne
  intro slot bounded
  have zero : slot=0 := by omega
  subst slot
  simp only [BitVec.add_zero]
  have number : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
  rw [number]
  exact offset_address_ne _ index length.toNat (by omega) (by omega) (by omega)

/-- The final buffered byte is the exact low argument byte. -/
theorem put_char_last_byte (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (shortBuffer : length.toNat < 65536) :
    (putCharMemory mem base length byte).get? ((base+2121216).toBitVec+length.toBitVec)=some byte := by
  unfold putCharMemory
  rw [Mem.get?_storeInt_of_ne _ _ _ 8 _ (by
    intro slot bounded
    have number : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
    rw [number]
    exact (put_char_counter_disjoint base length.toNat slot shortBuffer bounded).symm)]
  have stored := stored_byte mem ((base+2121216).toBitVec+length.toBitVec) 1 0 byte.toBitVec.toInt
    (by decide) (by decide)
  simpa [byte_toBytes] using stored

/-- The stored length is the exact nonwrapping natural successor. -/
theorem put_char_count_word (mem : DataMem) (base : Int64) (length : UInt64)
    (byte : UInt8) (shortBuffer : length.toNat < 65536) :
    Mem.loadInt (putCharMemory mem base length byte) (base+2121184).toBitVec 8=
      some ((length.toNat+1 : Nat) : Int) := by
  have stored := load_stored_u64
    (Mem.storeInt mem ((base+2121216).toBitVec+length.toBitVec) 1 byte.toBitVec.toInt)
    (base+2121184).toBitVec (length+1).toBitVec
  have number : (length+1).toNat=length.toNat+1 := by
    rw [UInt64.toNat_add]
    change (length.toNat+1)%2^64=length.toNat+1
    exact Nat.mod_eq_of_lt (by omega)
  change Mem.loadInt (putCharMemory mem base length byte) (base+2121184).toBitVec 8=
    some ((length+1).toNat : Int) at stored
  rw [number] at stored
  exact stored

end Mochi.Machine.Mread.Syscall
