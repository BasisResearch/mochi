import MochiMmap.HeaderWords

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The low qword of an encoded pair is its complete unsigned low operand. -/
theorem pair_low_bytes (high low : BitVec 64) :
    Int.ofBytes ((Int.toBytes 16 (high ++ low).toInt).take 8)=low.toNat := by
  rw [toBytes_take_prefix 16 8 _ (by decide),ofBytes_toBytes]
  simp only [Int.take,BitVec.toInt_append]
  simp only [show ((64 : Nat) == 0)=false by decide,Bool.false_eq_true,↓reduceIte,
    show 8*8=64 by rfl]
  rw [Int.mul_add_emod_self_left]
  apply Int.emod_eq_of_lt
  · omega
  · exact_mod_cast low.isLt

/-- The high qword of an encoded pair is its complete unsigned high operand. -/
theorem pair_high_bytes (high low : BitVec 64) :
    Int.ofBytes ((Int.toBytes 16 (high ++ low).toInt).drop 8)=high.toNat := by
  have hdrop := toBytes_drop_chunk 8 8 (high ++ low).toInt
  rw [show 8+8=16 by rfl] at hdrop
  rw [hdrop,ofBytes_toBytes]
  simp only [BitVec.toInt_append,show ((64 : Nat) == 0)=false by decide,
    Bool.false_eq_true,↓reduceIte]
  have hq : ((2^64 : Int)*high.toInt+low.toNat)/(256^8)=high.toInt := by
    rw [show (256^8 : Int)=2^64 by decide,Int.mul_add_ediv_left high.toInt low.toNat (by decide)]
    have hv : (low.toNat : Int)/2^64=0 := by
      apply Int.ediv_eq_zero_of_lt
      · omega
      · exact_mod_cast low.isLt
    rw [hv,Int.add_zero]
  rw [hq]
  simpa only [Int.take,show 8*8=64 by rfl] using BitVec.toInt_emod_two_pow high

theorem pair_store_low (mem : DataMem) (address : BitVec 64) (high low : BitVec 64) :
    Mem.loadInt (Mem.storeInt mem address 16 (high ++ low).toInt) address 8=some low.toNat := by
  have hsame : Mem.loadInt (Mem.storeInt mem address 16 (high ++ low).toInt) address 8=
      Mem.loadInt (Mem.storeInt mem address 8 (high ++ low).toInt) address 8 := by
    apply Mem.loadInt_congr
    intro i hi
    rw [stored_byte mem address 16 i _ (by omega) (by decide),
      stored_byte mem address 8 i _ hi (by decide)]
    have hbytes := congrArg (fun bs : List UInt8 => bs[i]?)
      (toBytes_take_prefix 16 8 (high ++ low).toInt (by decide))
    simpa [List.getElem?_take,hi] using hbytes
  rw [hsame,Mem.loadInt_storeInt mem address 8 (high ++ low).toInt (by decide)]
  have h := pair_low_bytes high low
  rw [toBytes_take_prefix 16 8 (high ++ low).toInt (by decide)] at h
  rw [h]
  rfl

theorem pair_store_high (mem : DataMem) (address : BitVec 64) (high low : BitVec 64) :
    Mem.loadInt (Mem.storeInt mem address 16 (high ++ low).toInt) (address+8#64) 8=some high.toNat := by
  have hdrop := toBytes_drop_chunk 8 8 (high ++ low).toInt
  rw [show 8+8=16 by rfl] at hdrop
  have hsame : Mem.loadInt (Mem.storeInt mem address 16 (high ++ low).toInt) (address+8#64) 8=
      Mem.loadInt (Mem.storeInt mem (address+8#64) 8 ((high ++ low).toInt/256^8)) (address+8#64) 8 := by
    apply Mem.loadInt_congr
    intro i hi
    have haddr : address+8#64+BitVec.ofNat 64 i=address+BitVec.ofNat 64 (8+i) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    rw [stored_byte mem (address+8#64) 8 i _ hi (by decide),haddr,
      stored_byte mem address 16 (8+i) _ (by omega) (by decide)]
    have hbytes := congrArg (fun bs : List UInt8 => bs[i]?) hdrop
    simpa only [List.getElem?_drop] using hbytes
  rw [hsame,Mem.loadInt_storeInt mem (address+8#64) 8 ((high ++ low).toInt/256^8) (by decide)]
  have h := pair_high_bytes high low
  rw [hdrop] at h
  rw [h]
  rfl

end Mochi.Machine.Mmap
