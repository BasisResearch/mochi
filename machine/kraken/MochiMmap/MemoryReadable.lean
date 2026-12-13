import MochiMmap.MapHeaderWords

namespace Mochi.Machine.Mmap
open Std Std.ExtHashMap

/-- An ordinary store retains ordinary RAM at every previously readable byte. -/
theorem store_int_readable_byte (mem : DataMem) (target address : BitVec 64)
    (width : Nat) (value : Int) (byte : UInt8) (h : mem.get? address = some byte) :
    ∃ newer : UInt8, (Mem.storeInt mem target width value).get? address = some newer := by
  simp only [Mem.storeInt,Mem.storeBytes,get?_eq_getElem?,union_eq,getElem?_union]
  cases hn : ((Int.toBytes width value).At target)[address]? with
  | none => exact ⟨byte,by simpa only [Option.or,←get?_eq_getElem?] using h⟩
  | some newer => exact ⟨newer,rfl⟩

/-- A finite range of ordinary readable bytes supplies a complete word load. -/
theorem load_bytes_of_readable (mem : DataMem) (address : BitVec 64) (width : Nat)
    (h : ∀ i, i < width → ∃ byte : UInt8, mem.get? (address+BitVec.ofNat 64 i) = some byte) :
    ∃ bytes : List UInt8, Mem.loadBytes mem address width = some bytes := by
  let bytes := (List.range width).map (fun i => (mem.get? (address+BitVec.ofNat 64 i)).getD 0)
  refine ⟨bytes,?_⟩
  have hget (i : Nat) (hi : i < width) : mem.get? (address+BitVec.ofNat 64 i) =
      some ((mem.get? (address+BitVec.ofNat 64 i)).getD 0) := by
    obtain ⟨byte,hbyte⟩ := h i hi
    rw [hbyte]
    rfl
  unfold Mem.loadBytes
  rw [List.map_congr_left (fun i hi => hget i (List.mem_range.mp hi))]
  simpa only [bytes,List.map_map,Function.comp_def] using List.allSome_map_some bytes

/-- Stores preserve readability of a complete old word, including when
the byte ranges overlap. The later word value may change. -/
theorem store_int_readable_word (mem : DataMem) (target address : BitVec 64)
    (writeWidth readWidth : Nat) (value old : Int)
    (h : Mem.loadInt mem address readWidth = some old) :
    ∃ newer : Int, Mem.loadInt (Mem.storeInt mem target writeWidth value) address readWidth = some newer := by
  obtain ⟨bytes,hbytes⟩ : ∃ bytes : List UInt8, Mem.loadBytes mem address readWidth = some bytes := by
    cases hb : Mem.loadBytes mem address readWidth with
    | none => simp only [Mem.loadInt,hb,Option.map_none,reduceCtorEq] at h
    | some bytes => exact ⟨bytes,rfl⟩
  have hmap := List.allSome_eq_map_some hbytes
  have hlen : readWidth = bytes.length := by
    have hh := congrArg List.length hmap
    simpa only [Mem.loadBytes,List.length_map,List.length_range] using hh
  obtain ⟨newBytes,hnew⟩ := load_bytes_of_readable (Mem.storeInt mem target writeWidth value) address readWidth (by
    intro i hi
    have hget := get_of_load_bytes mem address bytes readWidth hbytes i (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at hget
    exact store_int_readable_byte mem target (address+BitVec.ofNat 64 i) writeWidth value bytes[i] hget)
  refine ⟨Int.ofBytes newBytes,?_⟩
  rw [Mem.loadInt,hnew]
  rfl

end Mochi.Machine.Mmap
