import MochiMread.TextLatinAsciiStores

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The native count-first insertion has the same RAM as the existing byte-first insertion model. -/
theorem text_byte_word_store_commute (mem : DataMem) (wordAddress byteAddress : BitVec 64)
    (wordValue byteValue : Int)
    (separate : ∀ index, index<8 → byteAddress≠wordAddress+BitVec.ofNat 64 index) :
    Mem.storeInt (Mem.storeInt mem wordAddress 8 wordValue) byteAddress 1 byteValue=
      Mem.storeInt (Mem.storeInt mem byteAddress 1 byteValue) wordAddress 8 wordValue := by
  apply Std.ExtHashMap.ext_getElem?
  intro address
  rw [←Std.ExtHashMap.get?_eq_getElem?,←Std.ExtHashMap.get?_eq_getElem?]
  by_cases byteHere : address=byteAddress
  · subst address
    rw [Mem.get?_storeInt_of_ne _ _ _ 8 _ separate]
    have left := stored_byte (Mem.storeInt mem wordAddress 8 wordValue) byteAddress 1 0 byteValue
      (by decide) (by decide)
    have right := stored_byte mem byteAddress 1 0 byteValue (by decide) (by decide)
    simpa only [BitVec.add_zero] using left.trans right.symm
  · have byteFrame : ∀ previous : DataMem,
        (Mem.storeInt previous byteAddress 1 byteValue).get? address=previous.get? address := by
      intro previous
      apply Mem.get?_storeInt_of_ne
      intro index inside
      have zero : index=0 := by omega
      subst index
      simpa only [BitVec.add_zero] using byteHere
    rw [byteFrame]
    by_cases wordHere : ∃ index, index<8 ∧ address=wordAddress+BitVec.ofNat 64 index
    · obtain ⟨index,inside,rfl⟩ := wordHere
      rw [stored_byte _ wordAddress 8 index wordValue inside (by decide),
        stored_byte _ wordAddress 8 index wordValue inside (by decide)]
    · have outside : ∀ index, index<8 → address≠wordAddress+BitVec.ofNat 64 index := by
        intro index inside same
        exact wordHere ⟨index,inside,same⟩
      rw [Mem.get?_storeInt_of_ne _ _ _ 8 _ outside,
        Mem.get?_storeInt_of_ne _ _ _ 8 _ outside,byteFrame]

theorem text_word_store_overwrite (mem : DataMem) (address : BitVec 64) (oldValue value : Int) :
    Mem.storeInt (Mem.storeInt mem address 8 oldValue) address 8 value=Mem.storeInt mem address 8 value := by
  apply Std.ExtHashMap.ext_getElem?
  intro selected
  rw [←Std.ExtHashMap.get?_eq_getElem?,←Std.ExtHashMap.get?_eq_getElem?]
  by_cases inside : ∃ index, index<8 ∧ selected=address+BitVec.ofNat 64 index
  · obtain ⟨index,bounded,rfl⟩ := inside
    rw [stored_byte _ address 8 index value bounded (by decide),
      stored_byte _ address 8 index value bounded (by decide)]
  · have outside : ∀ index, index<8 → selected≠address+BitVec.ofNat 64 index := by
      intro index bounded same
      exact inside ⟨index,bounded,same⟩
    rw [Mem.get?_storeInt_of_ne _ _ _ 8 value outside,
      Mem.get?_storeInt_of_ne _ _ _ 8 value outside,
      Mem.get?_storeInt_of_ne _ _ _ 8 oldValue outside]

end Mochi.Machine.Mread
