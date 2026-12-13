import MochiMmap.MapHeaderWords
import MochiMmap.HeaderLayout

namespace Mochi.Machine.Mmap

def mapHeaderQwordMemory (mem : DataMem) (header : BitVec 64) (count : Nat)
    (first last : List UInt8) : DataMem :=
  let copiedLast := Mem.storeInt mem (header+BitVec.ofNat 64 (count-8)) 8
    (BitVec.ofInt 64 (Int.ofBytes last)).toInt
  if count=8 then copiedLast else
    Mem.storeInt copiedLast header 8 (BitVec.ofInt 64 (Int.ofBytes first)).toInt

theorem load_byte_of_load_bytes (mem : DataMem) (address : BitVec 64) (bytes : List UInt8) (n i : Nat)
    (h : Mem.loadBytes mem address n = some bytes) (hi : i < bytes.length) :
    Mem.loadInt mem (address+BitVec.ofNat 64 i) 1 = some ((bytes[i]?.getD 0).toNat : Int) := by
  rw [Mem.loadInt_one,get_of_load_bytes mem address bytes n h i hi,
    List.getElem?_eq_getElem hi,Option.getD_some,Option.map_some]

/-- The emitted first/last eight-byte copies recover the complete saved
header for every count from eight through sixteen, including overlap. -/
theorem map_header_qword_memory_bytes (mem : DataMem) (header : BitVec 64) (count : Nat)
    (first last : List UInt8) (byte : Nat → UInt8) (hlo : 8 ≤ count) (hhi : count ≤ 16)
    (hfirst : first.length=8) (hlast : last.length=8)
    (hfirstBytes : ∀ i, i < 8 → first[i]?.getD 0 = byte i)
    (hlastBytes : ∀ i, i < 8 → last[i]?.getD 0 = byte (count-8+i)) :
    ∀ i, i < count → Mem.loadInt (mapHeaderQwordMemory mem header count first last)
      (header+BitVec.ofNat 64 i) 1 = some ((byte i).toNat : Int) := by
  let copiedLast := Mem.storeInt mem (header+BitVec.ofNat 64 (count-8)) 8
    (BitVec.ofInt 64 (Int.ofBytes last)).toInt
  have hcopyLast : Mem.loadBytes copiedLast (header+BitVec.ofNat 64 (count-8)) 8 = some last := by
    have h := store_loaded_word_bytes mem (header+BitVec.ofNat 64 (count-8)) last (by omega)
    rw [hlast] at h
    exact h
  intro i hi
  by_cases he : count=8
  · subst count
    have h := load_byte_of_load_bytes copiedLast (header+BitVec.ofNat 64 (8-8)) last 8 i hcopyLast (by omega)
    simpa [mapHeaderQwordMemory,copiedLast,hlastBytes i hi] using h
  · rw [mapHeaderQwordMemory,ite_eq_right he]
    change Mem.loadInt (Mem.storeInt copiedLast header 8 (BitVec.ofInt 64 (Int.ofBytes first)).toInt)
      (header+BitVec.ofNat 64 i) 1 = _
    by_cases hprefix : i < 8
    · have hcopyFirst : Mem.loadBytes
          (Mem.storeInt copiedLast header 8 (BitVec.ofInt 64 (Int.ofBytes first)).toInt) header 8 = some first := by
        have h := store_loaded_word_bytes copiedLast header first (by omega)
        rw [hfirst] at h
        exact h
      have h := load_byte_of_load_bytes _ header first 8 i hcopyFirst (by omega)
      simpa only [hfirstBytes i hprefix] using h
    · have hother := load_store_offsets_disjoint copiedLast header 0 i 8 1
        (BitVec.ofInt 64 (Int.ofBytes first)).toInt (by decide) (by omega) (Or.inl (by omega))
      simp only [BitVec.add_zero] at hother
      rw [hother]
      have haddr : header+BitVec.ofNat 64 i =
          (header+BitVec.ofNat 64 (count-8))+BitVec.ofNat 64 (i-(count-8)) := by
        rw [BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_sub_cancel' (by omega)]
      rw [haddr]
      have h := load_byte_of_load_bytes copiedLast (header+BitVec.ofNat 64 (count-8)) last
        8 (i-(count-8)) hcopyLast (by omega)
      have hi : count-8+(i-(count-8)) = i := by omega
      simpa only [hlastBytes (i-(count-8)) (by omega),hi] using h

/-- Both possibly overlapping writes preserve every selected byte outside
the sixteen-byte header destination. -/
theorem map_header_qword_memory_frame (owned : BitVec 64 → Prop) (mem : DataMem)
    (header : BitVec 64) (count : Nat) (first last : List UInt8) (hlo : 8 ≤ count) (hhi : count ≤ 16)
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ header+BitVec.ofNat 64 i) :
    ∀ p, owned p → (mapHeaderQwordMemory mem header count first last).get? p = mem.get? p := by
  let copiedLast := Mem.storeInt mem (header+BitVec.ofNat 64 (count-8)) 8
    (BitVec.ofInt 64 (Int.ofBytes last)).toInt
  have hlast (p : BitVec 64) (hp : owned p) : copiedLast.get? p = mem.get? p := by
    apply Mem.get?_storeInt_of_ne
    intro i hi
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hseparate p hp (count-8+i) (by omega)
  intro p hp
  unfold mapHeaderQwordMemory
  split
  · exact hlast p hp
  · exact (Mem.get?_storeInt_of_ne copiedLast header p 8 _
      (fun i hi => hseparate p hp i (by omega))).trans (hlast p hp)

end Mochi.Machine.Mmap
