import MochiMmap.MapHeaderQwords

namespace Mochi.Machine.Mmap

/-- The two emitted four-byte writes for a header of four through seven bytes. -/
def mapHeaderDwordMemory (mem : DataMem) (header : BitVec 64) (count : Nat)
    (first last : List UInt8) : DataMem :=
  Mem.storeInt (Mem.storeInt mem header 4 (BitVec.ofInt 32 (Int.ofBytes first)).toInt)
    (header+BitVec.ofNat 64 (count-4)) 4 (BitVec.ofInt 32 (Int.ofBytes last)).toInt

/-- The last word replaces exactly the shared portion of the first word. -/
theorem map_header_dword_memory_bytes (mem : DataMem) (header : BitVec 64) (count : Nat)
    (first last : List UInt8) (byte : Nat → UInt8) (hlo : 4 ≤ count) (hhi : count ≤ 7)
    (hfirst : first.length=4) (hlast : last.length=4)
    (hfirstBytes : ∀ i, i < 4 → first[i]?.getD 0 = byte i)
    (hlastBytes : ∀ i, i < 4 → last[i]?.getD 0 = byte (count-4+i)) :
    ∀ i, i < count → Mem.loadInt (mapHeaderDwordMemory mem header count first last)
      (header+BitVec.ofNat 64 i) 1 = some ((byte i).toNat : Int) := by
  let copiedFirst := Mem.storeInt mem header 4 (BitVec.ofInt 32 (Int.ofBytes first)).toInt
  have hcopyFirst : Mem.loadBytes copiedFirst header 4 = some first := by
    have h := store_loaded_word_bytes mem header first (by omega)
    rw [hfirst] at h
    exact h
  have hcopyLast : Mem.loadBytes (mapHeaderDwordMemory mem header count first last)
      (header+BitVec.ofNat 64 (count-4)) 4 = some last := by
    have h := store_loaded_word_bytes copiedFirst (header+BitVec.ofNat 64 (count-4)) last (by omega)
    rw [hlast] at h
    exact h
  intro i hi
  by_cases hlastPart : count-4 ≤ i
  · have haddr : header+BitVec.ofNat 64 i =
        (header+BitVec.ofNat 64 (count-4))+BitVec.ofNat 64 (i-(count-4)) := by
      rw [BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_sub_cancel' hlastPart]
    rw [haddr]
    have h := load_byte_of_load_bytes _ (header+BitVec.ofNat 64 (count-4)) last 4
      (i-(count-4)) hcopyLast (by omega)
    have hi : count-4+(i-(count-4))=i := by omega
    simpa only [hlastBytes (i-(count-4)) (by omega),hi] using h
  · have hother := load_store_offsets_disjoint copiedFirst header (count-4) i 4 1
        (BitVec.ofInt 32 (Int.ofBytes last)).toInt (by omega) (by omega) (Or.inr (by omega))
    change Mem.loadInt (Mem.storeInt copiedFirst (header+BitVec.ofNat 64 (count-4)) 4
      (BitVec.ofInt 32 (Int.ofBytes last)).toInt) (header+BitVec.ofNat 64 i) 1 = _
    rw [hother]
    have h := load_byte_of_load_bytes copiedFirst header first 4 i hcopyFirst (by omega)
    simpa only [hfirstBytes i (by omega)] using h

theorem map_header_dword_memory_frame (owned : BitVec 64 → Prop) (mem : DataMem)
    (header : BitVec 64) (count : Nat) (first last : List UInt8) (hlo : 4 ≤ count) (hhi : count ≤ 7)
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ header+BitVec.ofNat 64 i) :
    ∀ p, owned p → (mapHeaderDwordMemory mem header count first last).get? p = mem.get? p := by
  let copiedFirst := Mem.storeInt mem header 4 (BitVec.ofInt 32 (Int.ofBytes first)).toInt
  intro p hp
  apply (Mem.get?_storeInt_of_ne copiedFirst (header+BitVec.ofNat 64 (count-4)) p 4 _ ?_).trans
  · exact Mem.get?_storeInt_of_ne mem header p 4 _ (fun i hi => hseparate p hp i (by omega))
  · intro i hi
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hseparate p hp (count-4+i) (by omega)

end Mochi.Machine.Mmap
