import MochiMread.FillIteration

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Repeated byte lanes have the same little-endian numeric value as the list. -/
theorem repeated_byte_value (byte : UInt8) (count : Nat) :
    (byte.toBitVec.replicate count).toNat=Nat.ofBytes (List.replicate count byte) := by
  induction count with
  | zero => simp [Nat.ofBytes]
  | succ count induction =>
    rw [BitVec.replicate_succ']
    simp only [BitVec.toNat_cast,BitVec.toNat_append_eq_mul_add,induction,
      List.replicate_succ,Nat.ofBytes_cons]
    rfl

theorem ofBytes_nat_cast (bytes : List UInt8) :
    (Nat.ofBytes bytes : Int)=Int.ofBytes bytes := by
  induction bytes with
  | nil => rfl
  | cons byte bytes induction =>
    simp only [Nat.ofBytes_cons,Int.ofBytes_cons,Int.natCast_add,Int.natCast_mul,induction]
    rfl

theorem repeated_byte_word (byte : UInt8) (count : Nat) :
    byte.toBitVec.replicate count=
      BitVec.ofInt (8*count) (Int.ofBytes (List.replicate count byte)) := by
  rw [←ofBytes_nat_cast,BitVec.ofInt_natCast,←repeated_byte_value]
  simpa only [BitVec.setWidth_eq] using
    (BitVec.ofNat_toNat (8*count) (byte.toBitVec.replicate count)).symm

theorem repeated_byte_encoding (byte : UInt8) (count : Nat) :
    Int.toBytes count (byte.toBitVec.replicate count).toInt=List.replicate count byte := by
  rw [repeated_byte_word,BitVec.toInt_ofInt]
  have encoded := loaded_word_bytes (List.replicate count byte)
  simp only [BitVec.toInt_ofInt,List.length_replicate] at encoded
  exact encoded

/-- A vector fill writes the requested byte to every lane of its store. -/
theorem repeated_byte_store (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (count : Nat) (fits : count ≤ 2^64) :
    Mem.loadBytes (Mem.storeInt mem address count (byte.toBitVec.replicate count).toInt)
      address count=some (List.replicate count byte) := by
  rw [Mem.storeInt,repeated_byte_encoding]
  have stored := Mem.loadBytes_storeBytes mem address (List.replicate count byte)
    (by simpa only [List.length_replicate] using fits)
  simpa only [List.length_replicate] using stored

theorem repeated_byte_load (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (count index : Nat) (fits : count ≤ 2^64) (small : index < count) :
    Mem.loadInt (Mem.storeInt mem address count (byte.toBitVec.replicate count).toInt)
      (address+BitVec.ofNat 64 index) 1=some (byte.toNat : Int) := by
  have stored := repeated_byte_store mem address byte count fits
  have selected := load_byte_of_load_bytes _ address (List.replicate count byte) count index
    stored (by simpa only [List.length_replicate] using small)
  simpa [List.getElem?_replicate,small] using selected

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap

/-- The two 32-byte stores fill every byte of the unrolled vector block. -/
theorem fill_vector_pair_load (mem : DataMem) (destination : BitVec 64) (byte : UInt8)
    (offset : Nat) (small : offset < 64) :
    Mem.loadInt
      (Mem.storeInt (Mem.storeInt mem destination 32 (byte.toBitVec.replicate 32).toInt)
        (destination+32#64) 32 (byte.toBitVec.replicate 32).toInt)
      (destination+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := by
  let first := Mem.storeInt mem destination 32 (byte.toBitVec.replicate 32).toInt
  by_cases headChunk : offset < 32
  · have other := load_store_offsets_disjoint first destination 32 offset 32 1
      (byte.toBitVec.replicate 32).toInt (by decide) (by omega) (Or.inr (by omega))
    rw [other]
    exact repeated_byte_load mem destination byte 32 offset (by decide) headChunk
  · have position : destination+BitVec.ofNat 64 offset=
        (destination+32#64)+BitVec.ofNat 64 (offset-32) := by
      rw [BitVec.add_assoc,←BitVec.ofNat_add]
      rw [show 32+(offset-32)=offset by omega]
    rw [position]
    exact repeated_byte_load first (destination+32#64) byte 32 (offset-32) (by decide) (by omega)

/-- Byte-wise destination availability supplies the complete vector write slot. -/
theorem writable_word_of_bytes (mem : DataMem) (address : BitVec 64) (width : Nat)
    (writable : ∀ index, index < width → ∃ old : Int,
      Mem.loadInt mem (address+BitVec.ofNat 64 index) 1=some old) :
    ∃ old : Int, Mem.loadInt mem address width=some old := by
  obtain ⟨bytes,loaded⟩ := load_bytes_of_readable mem address width (by
    intro index small
    obtain ⟨old,available⟩ := writable index small
    cases read : mem.get? (address+BitVec.ofNat 64 index) with
    | none => simp only [Mem.loadInt_one,read,Option.map_none,reduceCtorEq] at available
    | some byte => exact ⟨byte,rfl⟩)
  refine ⟨Int.ofBytes bytes,?_⟩
  rw [Mem.loadInt,loaded]
  rfl

/-- A 64-byte vector block changes exactly its selected byte window. -/
theorem fill_vector_window_load (mem : DataMem) (destination : BitVec 64) (byte : UInt8)
    (count index offset : Nat) (fits : count < 2^64) (block : index+64 ≤ count) (small : offset < count) :
    Mem.loadInt
      (Mem.storeInt (Mem.storeInt mem (destination+BitVec.ofNat 64 index) 32
        (byte.toBitVec.replicate 32).toInt) (destination+BitVec.ofNat 64 (index+32)) 32
        (byte.toBitVec.replicate 32).toInt)
      (destination+BitVec.ofNat 64 offset) 1=
        if index ≤ offset ∧ offset < index+64 then some (byte.toNat : Int)
        else Mem.loadInt mem (destination+BitVec.ofNat 64 offset) 1 := by
  by_cases window : index ≤ offset ∧ offset < index+64
  · rw [ite_eq_left window]
    have copied := fill_vector_pair_load mem (destination+BitVec.ofNat 64 index) byte
      (offset-index) (by omega)
    have readPosition : (destination+BitVec.ofNat 64 index)+BitVec.ofNat 64 (offset-index)=
        destination+BitVec.ofNat 64 offset := by
      rw [BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_sub_cancel' window.1]
    have writePosition : destination+BitVec.ofNat 64 (index+32)=
        (destination+BitVec.ofNat 64 index)+32#64 := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    simpa only [readPosition,←writePosition] using copied
  · rw [ite_eq_right window]
    let first := Mem.storeInt mem (destination+BitVec.ofNat 64 index) 32
      (byte.toBitVec.replicate 32).toInt
    have later := load_store_offsets_disjoint first destination (index+32) offset 32 1
      (byte.toBitVec.replicate 32).toInt (by omega) (by omega) (by omega)
    have earlier := load_store_offsets_disjoint mem destination index offset 32 1
      (byte.toBitVec.replicate 32).toInt (by omega) (by omega) (by omega)
    rw [later,earlier]

end Mochi.Machine.Mread
