import MochiMread.PutSliceZeroPointer
import MochiMmap.MemoryReadable

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
open Std Std.ExtHashMap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Writing back the complete word just loaded preserves every ordinary RAM byte. -/
theorem put_slice_store_loaded_word (mem : DataMem) (address : BitVec 64) (word : Int)
    (readable : Mem.loadInt mem address 8=some word) : Mem.storeInt mem address 8 word=mem := by
  cases loaded : Mem.loadBytes mem address 8 with
  | none => simp only [Mem.loadInt,loaded,Option.map_none,reduceCtorEq] at readable
  | some bytes =>
    have mapped := List.allSome_eq_map_some loaded
    have length : bytes.length=8 := by
      have sizes := congrArg List.length mapped
      simpa only [Mem.loadBytes,List.length_map,List.length_range] using sizes.symm
    have value : Int.ofBytes bytes=word := by
      rw [Mem.loadInt,loaded] at readable
      exact Option.some.inj readable
    have restored : Int.toBytes 8 word=bytes := by
      rw [←value,←length]
      exact Int.toBytes_ofBytes_all bytes
    apply Std.ExtHashMap.ext_getElem?
    intro p
    simp only [Mem.storeInt,restored,Mem.storeBytes,union_eq,getElem?_union]
    rw [get?_At bytes address p (by omega)]
    by_cases inside : (p-address).toNat<bytes.length
    · have position : p=address+BitVec.ofNat 64 (p-address).toNat := by
        rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm address,BitVec.sub_add_cancel]
      have known := get_of_load_bytes mem address bytes 8 loaded (p-address).toNat inside
      rw [←position] at known
      simp only [get?_eq_getElem?] at known
      rw [←known]
      cases mem[p]? <;> rfl
    · rw [List.getElem?_eq_none (by omega)]
      cases mem[p]? <;> rfl

/-- The admitted touched counter is represented by the same signed and unsigned native word. -/
theorem put_slice_small_counter_int (value : UInt64) (bounded : value.toNat≤262143) :
    value.toBitVec.toInt=(value.toNat : Int) := by
  apply BitVec.toInt_eq_toNat_of_lt
  change 2*value.toNat<2^64
  omega

/-- The real zero-length counter store preserves its entire original memory. -/
theorem put_slice_zero_counter_memory (mem : DataMem) (address : BitVec 64) (value : UInt64)
    (word : Mem.loadInt mem address 8=some (value.toNat : Int)) (bounded : value.toNat≤262143) :
    Mem.storeInt mem address 8 value.toBitVec.toInt=mem := by
  rw [put_slice_small_counter_int value bounded]
  exact put_slice_store_loaded_word mem address (value.toNat : Int) word

end Mochi.Machine.Mread
