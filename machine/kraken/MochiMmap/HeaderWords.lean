import MochiMmap.VectorHeader

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Taking a byte prefix agrees with encoding the narrower word. -/
theorem toBytes_take_prefix (n k : Nat) (value : Int) (h : k ≤ n) :
    (Int.toBytes n value).take k = Int.toBytes k value := by
  induction k generalizing n value with
  | zero => simp [Int.toBytes]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Int.toBytes,List.take_succ_cons]
      rw [ih n (value/256) (by omega)]

theorem duplicate_low_bytes (value : BitVec 64) :
    Int.ofBytes ((Int.toBytes 16 (value ++ value).toInt).take 8) = value.toNat := by
  rw [toBytes_take_prefix 16 8 _ (by decide),ofBytes_toBytes]
  simp only [Int.take,BitVec.toInt_append]
  simp only [show ((64 : Nat) == 0) = false by decide,Bool.false_eq_true,↓reduceIte,
    show 8*8 = 64 by rfl]
  rw [Int.mul_add_emod_self_left]
  apply Int.emod_eq_of_lt
  · omega
  · exact_mod_cast value.isLt

theorem stored_byte (mem : DataMem) (address : BitVec 64) (size index : Nat) (value : Int)
    (hi : index < size) (hs : size ≤ 2^64) :
    (Mem.storeInt mem address size value).get? (address+BitVec.ofNat 64 index) =
      (Int.toBytes size value)[index]? := by
  have hb := get?_At_idx (Int.toBytes size value) address index (by omega)
    (by simpa only [Int.toBytes_length] using hs)
  have hindex : index < (Int.toBytes size value).length := by simpa only [Int.toBytes_length] using hi
  rw [Mem.storeInt,Mem.storeBytes,Std.ExtHashMap.get?_eq_getElem?,Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union,←Std.ExtHashMap.get?_eq_getElem?,hb,List.getElem?_eq_getElem hindex]
  rfl

/-- The low header word stores the exact unsigned array size. -/
theorem duplicate_store_size (mem : DataMem) (address : BitVec 64) (value : BitVec 64) :
    Mem.loadInt (Mem.storeInt mem address 16 (value ++ value).toInt) address 8 = some value.toNat := by
  have hsame : Mem.loadInt (Mem.storeInt mem address 16 (value ++ value).toInt) address 8 =
      Mem.loadInt (Mem.storeInt mem address 8 (value ++ value).toInt) address 8 := by
    apply Mem.loadInt_congr
    intro i hi
    rw [stored_byte mem address 16 i _ (by omega) (by decide),
      stored_byte mem address 8 i _ hi (by decide)]
    have hbytes := congrArg (fun bs : List UInt8 => bs[i]?)
      (toBytes_take_prefix 16 8 (value ++ value).toInt (by decide))
    simpa [List.getElem?_take,hi] using hbytes
  rw [hsame,Mem.loadInt_storeInt mem address 8 (value ++ value).toInt (by decide)]
  have h := duplicate_low_bytes value
  rw [toBytes_take_prefix 16 8 (value ++ value).toInt (by decide)] at h
  rw [h]
  rfl

theorem toBytes_drop_chunk (n k : Nat) (value : Int) :
    (Int.toBytes (n+k) value).drop n = Int.toBytes k (value/(256:Int)^n) := by
  induction n generalizing value with
  | zero => simp
  | succ n ih =>
    simp only [Nat.succ_add,Int.toBytes,List.drop_succ_cons]
    rw [ih,Int.ediv_ediv_of_nonneg (by decide)]
    simp only [Int.pow_succ,Int.mul_comm]

theorem duplicate_high_bytes (value : BitVec 64) :
    Int.ofBytes ((Int.toBytes 16 (value ++ value).toInt).drop 8) = value.toNat := by
  have hdrop := toBytes_drop_chunk 8 8 (value ++ value).toInt
  rw [show 8+8=16 by rfl] at hdrop
  rw [hdrop,ofBytes_toBytes]
  simp only [BitVec.toInt_append,show ((64 : Nat) == 0) = false by decide,
    Bool.false_eq_true,↓reduceIte]
  have hq : ((2^64 : Int)*value.toInt+value.toNat)/(256^8) = value.toInt := by
    rw [show (256^8 : Int) = 2^64 by decide,Int.mul_add_ediv_left value.toInt value.toNat (by decide)]
    have hv : (value.toNat : Int)/2^64 = 0 := by
      apply Int.ediv_eq_zero_of_lt
      · omega
      · exact_mod_cast value.isLt
    rw [hv,Int.add_zero]
  rw [hq]
  simpa only [Int.take,show 8*8=64 by rfl] using BitVec.toInt_emod_two_pow value

/-- The high header word stores the same unsigned capacity. -/
theorem duplicate_store_capacity (mem : DataMem) (address : BitVec 64) (value : BitVec 64) :
    Mem.loadInt (Mem.storeInt mem address 16 (value ++ value).toInt) (address+8#64) 8 = some value.toNat := by
  have hdrop := toBytes_drop_chunk 8 8 (value ++ value).toInt
  rw [show 8+8=16 by rfl] at hdrop
  have hsame : Mem.loadInt (Mem.storeInt mem address 16 (value ++ value).toInt) (address+8#64) 8 =
      Mem.loadInt (Mem.storeInt mem (address+8#64) 8 ((value ++ value).toInt/256^8)) (address+8#64) 8 := by
    apply Mem.loadInt_congr
    intro i hi
    have haddr : address+8#64+BitVec.ofNat 64 i = address+BitVec.ofNat 64 (8+i) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    rw [stored_byte mem (address+8#64) 8 i _ hi (by decide),haddr,
      stored_byte mem address 16 (8+i) _ (by omega) (by decide)]
    have hbytes := congrArg (fun bs : List UInt8 => bs[i]?) hdrop
    simpa only [List.getElem?_drop] using hbytes
  rw [hsame,Mem.loadInt_storeInt mem (address+8#64) 8 ((value ++ value).toInt/256^8) (by decide)]
  have h := duplicate_high_bytes value
  rw [hdrop] at h
  rw [h]
  rfl

end Mochi.Machine.Mmap
