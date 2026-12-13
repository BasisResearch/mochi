import MochiMmap.MapHeaderQwords

namespace Mochi.Machine.Mmap

def mapHeaderTinyMemory (mem : DataMem) (header : BitVec 64) (count : Nat)
    (first : UInt8) (last : List UInt8) : DataMem :=
  let copiedFirst := Mem.storeInt mem header 1 (BitVec.ofInt 8 (first.toNat : Int)).toInt
  if count=1 then copiedFirst else Mem.storeInt copiedFirst (header+BitVec.ofNat 64 (count-2)) 2
    (BitVec.ofInt 16 (Int.ofBytes last)).toInt

theorem map_header_tiny_memory_bytes (mem : DataMem) (header : BitVec 64) (count : Nat)
    (first : UInt8) (last : List UInt8) (byte : Nat → UInt8) (hlo : 1 ≤ count) (hhi : count ≤ 3)
    (hlast : last.length=2) (hfirstByte : first=byte 0)
    (hlastBytes : count ≠ 1 → ∀ i, i < 2 → last[i]?.getD 0 = byte (count-2+i)) :
    ∀ i, i < count → Mem.loadInt (mapHeaderTinyMemory mem header count first last)
      (header+BitVec.ofNat 64 i) 1 = some ((byte i).toNat : Int) := by
  let copiedFirst := Mem.storeInt mem header 1 (BitVec.ofInt 8 (first.toNat : Int)).toInt
  have hcopyFirst : Mem.loadBytes copiedFirst header 1 = some [first] := by
    have hs : Int.ofBytes [first] = (first.toNat : Int) := by
      simp only [Int.ofBytes_cons,show Int.ofBytes []=0 by rfl,Int.zero_mul,Int.zero_add]
    have h := store_loaded_word_bytes mem header [first] (by simp)
    change Mem.loadBytes (Mem.storeInt mem header 1 (BitVec.ofInt 8 (Int.ofBytes [first])).toInt)
      header 1 = some [first] at h
    rw [hs] at h
    exact h
  intro i hi
  by_cases hn1 : count=1
  · have hi0 : i=0 := by omega
    subst i
    have h := load_byte_of_load_bytes copiedFirst header [first] 1 0 hcopyFirst (by simp)
    simpa [mapHeaderTinyMemory,hn1,copiedFirst,hfirstByte] using h
  · have hcopyLast : Mem.loadBytes (mapHeaderTinyMemory mem header count first last)
        (header+BitVec.ofNat 64 (count-2)) 2 = some last := by
      have h := store_loaded_word_bytes copiedFirst (header+BitVec.ofNat 64 (count-2)) last (by omega)
      rw [hlast] at h
      simpa only [mapHeaderTinyMemory,ite_eq_right hn1] using h
    by_cases hlastPart : count-2 ≤ i
    · have haddr : header+BitVec.ofNat 64 i =
          (header+BitVec.ofNat 64 (count-2))+BitVec.ofNat 64 (i-(count-2)) := by
        rw [BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_sub_cancel' hlastPart]
      rw [haddr]
      have h := load_byte_of_load_bytes _ (header+BitVec.ofNat 64 (count-2)) last 2
        (i-(count-2)) hcopyLast (by omega)
      have hi : count-2+(i-(count-2))=i := by omega
      simpa only [hlastBytes hn1 (i-(count-2)) (by omega),hi] using h
    · have hother := load_store_offsets_disjoint copiedFirst header (count-2) i 2 1
          (BitVec.ofInt 16 (Int.ofBytes last)).toInt (by omega) (by omega) (Or.inr (by omega))
      rw [mapHeaderTinyMemory,ite_eq_right hn1]
      change Mem.loadInt (Mem.storeInt copiedFirst (header+BitVec.ofNat 64 (count-2)) 2
        (BitVec.ofInt 16 (Int.ofBytes last)).toInt) (header+BitVec.ofNat 64 i) 1 = _
      rw [hother]
      have hi0 : i=0 := by omega
      subst i
      have h := load_byte_of_load_bytes copiedFirst header [first] 1 0 hcopyFirst (by simp)
      simpa [hfirstByte] using h

theorem map_header_tiny_memory_frame (owned : BitVec 64 → Prop) (mem : DataMem)
    (header : BitVec 64) (count : Nat) (first : UInt8) (last : List UInt8) (hlo : 1 ≤ count) (hhi : count ≤ 3)
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ header+BitVec.ofNat 64 i) :
    ∀ p, owned p → (mapHeaderTinyMemory mem header count first last).get? p = mem.get? p := by
  let copiedFirst := Mem.storeInt mem header 1 (BitVec.ofInt 8 (first.toNat : Int)).toInt
  have hfirst (p : BitVec 64) (hp : owned p) : copiedFirst.get? p = mem.get? p :=
    Mem.get?_storeInt_of_ne mem header p 1 _ (fun i hi => hseparate p hp i (by omega))
  intro p hp
  unfold mapHeaderTinyMemory
  split
  · exact hfirst p hp
  · apply (Mem.get?_storeInt_of_ne copiedFirst (header+BitVec.ofNat 64 (count-2)) p 2 _ ?_).trans (hfirst p hp)
    intro i hi
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hseparate p hp (count-2+i) (by omega)

end Mochi.Machine.Mmap
