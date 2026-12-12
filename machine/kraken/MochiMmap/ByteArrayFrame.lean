import MochiMmap.ByteArrayABI
import MochiMmap.Stack

namespace Mochi.Machine.Mmap

/-- Selected tag and size bytes transport the existing array metadata. -/
theorem ByteArrayMeta.frame {before after : DataMem} {owned : BitVec 64 → Prop}
    {pointer : UInt64} {B : ByteArray} (h : ByteArrayMeta before pointer B)
    (hframe : ∀ p, owned p → after.get? p = before.get? p)
    (htag : ∀ i, i < 1 → owned (pointer.toBitVec+7#64+BitVec.ofNat 64 i))
    (hsize : ∀ i, i < 8 → owned (pointer.toBitVec+8#64+BitVec.ofNat 64 i)) :
    ByteArrayMeta after pointer B := by
  refine ⟨h.sizeBound,?_,?_⟩
  · rw [loadInt_frame _ _ hframe htag]
    exact h.tag
  · rw [loadInt_frame _ _ hframe hsize]
    exact h.size

end Mochi.Machine.Mmap
