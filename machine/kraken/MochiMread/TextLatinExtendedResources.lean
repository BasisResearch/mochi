import MochiMread.TextLatinExtendedStores

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem text_latin_low_byte_of_word (word : BitVec 32) :
    (UInt64.ofBitVec (word.setWidth 64)).toBitVec.take 8=word.setWidth 8 := by
  change (word.setWidth 64).extractLsb' 0 8=word.setWidth 8
  rw [←BitVec.setWidth_eq_extractLsb' (by decide : 8≤64)]
  exact BitVec.setWidth_setWidth_of_le _ (by decide : 8≤64)

theorem text_latin_count_after_leading (mem : DataMem) (base : Int64) (length : UInt64)
    (leading : UInt8) (old : Int) (shortBuffer : length.toNat<65536)
    (readable : Mem.loadInt mem (base+2118208).toBitVec 8=some old) :
    Mem.loadInt
      (Mem.storeInt mem ((base+2118240).toBitVec+length.toBitVec) 1 leading.toBitVec.toInt)
      (base+2118208).toBitVec 8=some old := by
  have frame : Mem.loadInt
      (Mem.storeInt mem ((base+2118240).toBitVec+length.toBitVec) 1 leading.toBitVec.toInt)
      (base+2118208).toBitVec 8=Mem.loadInt mem (base+2118208).toBitVec 8 := by
    apply Mem.loadInt_congr
    intro index inside
    apply Mem.get?_storeInt_of_ne
    intro slot slotInside
    have zero : slot=0 := by omega
    subst slot
    have bits : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
    simpa only [BitVec.add_zero,bits] using
      text_latin_counter_disjoint base length.toNat index shortBuffer inside
  rw [frame]
  exact readable

theorem text_latin_second_byte_after_stores (mem : DataMem) (base : Int64) (length : UInt64)
    (leading : UInt8) (countValue old : Int) (room : length.toNat≤65534)
    (readable : Mem.loadInt mem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some old) :
    Mem.loadInt
      (Mem.storeInt
        (Mem.storeInt mem ((base+2118240).toBitVec+length.toBitVec) 1 leading.toBitVec.toInt)
        (base+2118208).toBitVec 8 countValue)
      ((base+2118240).toBitVec+(length+1).toBitVec) 1=some old := by
  have next := text_latin_next_count length room
  have original : Mem.loadInt
      (Mem.storeInt
        (Mem.storeInt mem ((base+2118240).toBitVec+length.toBitVec) 1 leading.toBitVec.toInt)
        (base+2118208).toBitVec 8 countValue)
      ((base+2118240).toBitVec+(length+1).toBitVec) 1=
      Mem.loadInt mem ((base+2118240).toBitVec+(length+1).toBitVec) 1 := by
    apply Mem.loadInt_congr
    intro index inside
    have zero : index=0 := by omega
    subst index
    simp only [BitVec.add_zero]
    rw [Mem.get?_storeInt_of_ne _ _ _ 8 _ (by
      intro slot slotInside
      have bits : (length+1).toBitVec=BitVec.ofNat 64 (length+1).toNat := by
        simpa only [UInt64.toNat_toBitVec,BitVec.setWidth_eq] using (BitVec.ofNat_toNat 64 (length+1).toBitVec).symm
      rw [bits]
      exact (text_latin_counter_disjoint base (length+1).toNat slot next.2 slotInside).symm)]
    apply Mem.get?_storeInt_of_ne
    intro slot slotInside
    have zeroSlot : slot=0 := by omega
    subst slot
    simp only [BitVec.add_zero]
    have left : (length+1).toBitVec=BitVec.ofNat 64 (length.toNat+1) := by
      rw [←next.1]
      simpa only [UInt64.toNat_toBitVec,BitVec.setWidth_eq] using (BitVec.ofNat_toNat 64 (length+1).toBitVec).symm
    have right : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
    rw [left,right]
    exact offset_address_ne _ (length.toNat+1) length.toNat (by omega) (by omega) (by omega)
  rw [original]
  exact readable

end Mochi.Machine.Mread
