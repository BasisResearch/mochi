module

public import MochiMmap.Rules

@[expose] public section
namespace Mochi.Machine.Mmap

/-- Lean v4.34.1's live scalar-array object header on the x86-64 ABI. -/
structure ByteArrayMeta (mem : DataMem) (pointer : UInt64) (B : ByteArray) : Prop where
  sizeBound : B.size < 2^64
  tag : Mem.loadInt mem (pointer.toBitVec+7#64) 1 = some 248
  size : Mem.loadInt mem (pointer.toBitVec+8#64) 8 = some B.size

/-- The array's bytes start immediately after its three-word header. -/
structure ByteArrayMemory (mem : DataMem) (pointer : UInt64) (B : ByteArray) : Prop
    extends ByteArrayMeta mem pointer B where
  byte : ∀ i : BitVec 64, i.toNat < B.size →
    Mem.loadInt mem (pointer.toBitVec+i+24#64) 1 = some (B[i.toNat]?.getD 0).toNat

theorem ByteArrayMeta.natSize {mem : DataMem} {pointer : UInt64} {B : ByteArray}
    (h : ByteArrayMeta mem pointer B) : B.size.toUInt64.toNat = B.size := by
  simp [Nat.toUInt64, Nat.mod_eq_of_lt h.sizeBound]

end Mochi.Machine.Mmap
