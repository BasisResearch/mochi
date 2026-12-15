import MochiMread.PutSliceSmallEntry
import MochiMmap.Fragments

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The unchanged byte-array slice has exactly the corresponding list fragment. -/
theorem put_slice_extract_list (bytes : ByteArray) (offset length : Nat) :
    (bytes.extract offset (offset+length)).toList=(bytes.toList.drop offset).take length := by
  simpa only [Nat.add_sub_cancel_left] using
    Mochi.Impl.BA.toList_extract bytes offset (offset+length)

/-- Admitted old slice bounds give the exact selected byte count. -/
theorem put_slice_extract_size (bytes : ByteArray) (offset length : Nat)
    (lengthBound : length≤bytes.size) (offsetBound : offset≤bytes.size-length) :
    (bytes.extract offset (offset+length)).size=length := by
  rw [ByteArray.size_extract,Nat.min_eq_left (show offset+length≤bytes.size by omega)]
  omega

/-- Original mapped payload bytes provide the exact old selected fragment at its shifted native pointer. -/
theorem put_slice_source_bytes (mem : DataMem) (address : BitVec 64) (bytes : ByteArray) (offset length : Nat)
    (loaded : BytesAt mem address bytes.toList)
    (lengthBound : length≤bytes.size) (offsetBound : offset≤bytes.size-length) :
    BytesAt mem (address+BitVec.ofNat 64 offset) (bytes.extract offset (offset+length)).toList := by
  have selectedSize : (bytes.extract offset (offset+length)).toList.length=length := by
    rw [Mochi.Impl.BA.toList_eq,Array.length_toList]
    exact put_slice_extract_size bytes offset length lengthBound offsetBound
  apply bytesAt_fragment address bytes.toList (bytes.extract offset (offset+length)).toList offset loaded
  · rw [selectedSize]
    exact (put_slice_extract_list bytes offset length).symm
  · rw [selectedSize,Mochi.Impl.BA.toList_eq,Array.length_toList]
    change offset+length≤bytes.size
    omega

/-- Every loaded selected byte is the actual native MOVZX result. -/
theorem put_slice_source_load (mem : DataMem) (address : BitVec 64) (bytes : List UInt8)
    (loaded : BytesAt mem address bytes) (index : Nat) (bounded : index<bytes.length) :
    Mem.loadInt mem (address+BitVec.ofNat 64 index) 1=some (bytes[index]!.toNat : Int) := by
  rw [Mem.loadInt_one,loaded index bounded]
  rfl

/-- The native loop's exact one-byte loads reconstruct the complete selected byte sequence. -/
theorem put_slice_bytes_of_loads (mem : DataMem) (address : BitVec 64) (bytes : List UInt8)
    (loaded : ∀ index, index<bytes.length →
      Mem.loadInt mem (address+BitVec.ofNat 64 index) 1=some (bytes[index]!.toNat : Int)) :
    BytesAt mem address bytes := by
  intro index bounded
  have read := loaded index bounded
  rw [Mem.loadInt_one] at read
  cases found : mem.get? (address+BitVec.ofNat 64 index) with
  | none => simp only [found,Option.map_none,reduceCtorEq] at read
  | some byte =>
    simp only [found,Option.map_some,Option.some.injEq] at read
    have equal : byte=bytes[index]! := UInt8.toNat_inj.mp (Int.ofNat.inj read)
    simpa only [equal] using found

end Mochi.Machine.Mread
