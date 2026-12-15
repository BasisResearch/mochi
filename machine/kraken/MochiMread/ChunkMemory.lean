import MochiMread.ChunkStep
import MochiMread.PutSliceSmallBytes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The outer native loop changes ordinary RAM only by overwriting the touched counter. -/
def PutSliceChunkMemory (original current : DataMem) (base : Int64) : Prop :=
  current=original ∨ ∃ value : Int,
    current=Mem.storeInt original (base+2119552).toBitVec 8 value

/-- The original physical bytes satisfy the loop's memory representation. -/
theorem PutSliceChunkMemory.refl (memory : DataMem) (base : Int64) :
    PutSliceChunkMemory memory memory base := Or.inl rfl

/-- Repeated actual counter stores preserve the same original-memory representation. -/
theorem PutSliceChunkMemory.store {original current base}
    (memory : PutSliceChunkMemory original current base) (value : Int) :
    PutSliceChunkMemory original (Mem.storeInt current (base+2119552).toBitVec 8 value) base := by
  apply Or.inr
  refine ⟨value,?_⟩
  rcases memory with same | ⟨previous,stored⟩
  · rw [same]
  · rw [stored]
    exact Mem.storeBytes_storeBytes original (base+2119552).toBitVec
      (Int.toBytes 8 previous) (Int.toBytes 8 value) (by simp only [Int.toBytes_length])

/-- Every byte outside the eight physical counter bytes retains its original value. -/
theorem PutSliceChunkMemory.outside {original current base}
    (memory : PutSliceChunkMemory original current base) (address : BitVec 64)
    (separate : ∀ index, index<8 → address≠(base+2119552).toBitVec+BitVec.ofNat 64 index) :
    current.get? address=original.get? address := by
  rcases memory with same | ⟨value,stored⟩
  · rw [same]
  · rw [stored]
    exact Mem.get?_storeInt_of_ne original (base+2119552).toBitVec address 8 value separate

/-- A represented immutable byte sequence survives all native counter stores under its explicit separation. -/
theorem PutSliceChunkMemory.bytes {original current base} (memory : PutSliceChunkMemory original current base)
    (address : BitVec 64) (bytes : List UInt8) (readable : BytesAt original address bytes)
    (separate : ∀ index, index<bytes.length → ∀ slot, slot<8 →
      address+BitVec.ofNat 64 index≠(base+2119552).toBitVec+BitVec.ofNat 64 slot) :
    BytesAt current address bytes := by
  intro index bounded
  exact (memory.outside _ (separate index bounded)).trans (readable index bounded)

/-- Native instruction bytes remain loaded through every counter overwrite. -/
theorem PutSliceChunkMemory.code {original current base} (memory : PutSliceChunkMemory original current base)
    (readable : BytesAt original base.toBitVec readerPutSliceBytes) :
    BytesAt current base.toBitVec readerPutSliceBytes := by
  apply memory.bytes _ _ readable
  intro index bounded slot inside
  exact put_slice_counter_code_disjoint base index slot
    (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside

/-- Readable immutable descriptors after any counter value supply every later real per-chunk advice table. -/
theorem PutSliceChunkMemory.maps {original current base count}
    (memory : PutSliceChunkMemory original current base)
    (maps : ∀ value : Int,
      PutSliceAdviceMaps (Mem.storeInt original (base+2119552).toBitVec 8 value) base count)
    (value : Int) :
    PutSliceAdviceMaps (Mem.storeInt current (base+2119552).toBitVec 8 value) base count := by
  rcases memory with same | ⟨previous,stored⟩
  · rw [same]
    exact maps value
  · rw [stored]
    have overwritten := Mem.storeBytes_storeBytes original (base+2119552).toBitVec
      (Int.toBytes 8 previous) (Int.toBytes 8 value) (by simp only [Int.toBytes_length])
    exact Eq.mpr (congrArg (fun ram => PutSliceAdviceMaps ram base count) overwritten) (maps value)

end Mochi.Machine.Mread
