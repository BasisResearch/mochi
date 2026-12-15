import MochiMread.TextEscapedSpanSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Std Std.ExtHashMap

/-- Applying the same physical store to both memories preserves their selected-byte equality. -/
theorem text_store_memory_frame (owned : BitVec 64 → Prop) (before after : DataMem)
    (target : BitVec 64) (width : Nat) (value : Int)
    (frame : ∀ address, owned address → after.get? address=before.get? address) :
    ∀ address, owned address →
      (Mem.storeInt after target width value).get? address=(Mem.storeInt before target width value).get? address := by
  intro address member
  have kept : after[address]?=before[address]? := by
    simpa only [get?_eq_getElem?] using frame address member
  simp only [Mem.storeInt,Mem.storeBytes,get?_eq_getElem?,union_eq,getElem?_union,kept]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_store_memory_frame
