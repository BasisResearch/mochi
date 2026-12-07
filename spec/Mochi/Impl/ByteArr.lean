import Mochi.Impl.BCodec

/-!
# Byte strings as `ByteArray`

The fast layer keeps line texts and stored objects as `ByteArray` (one
contiguous buffer) rather than `Bytes` (one cons cell per byte). The reference
keeps lists; the two are related by `ByteArray.toList`, which is a bijection
(`toList_toByteArray`, `toByteArray_toList`). `Codec.barr` encodes a
`ByteArray` exactly as `Codec.bytes` encodes its list.
-/

namespace Mochi.Impl

namespace BA

theorem toList_data (b : ByteArray) : b.toList = b.data.toList := toList_eq b

@[simp] theorem toList_toByteArray (l : List UInt8) : l.toByteArray.toList = l := by
  rw [toList_data, List.toList_data_toByteArray]

@[simp] theorem toByteArray_toList (b : ByteArray) : b.toList.toByteArray = b := by
  apply ByteArray.ext
  rw [List.data_toByteArray, toList_data, Array.toArray_toList]

theorem toList_inj {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [← toByteArray_toList a, h, toByteArray_toList]

theorem toList_eq_iff {a b : ByteArray} : a.toList = b.toList ↔ a = b :=
  ⟨toList_inj, fun h => h ▸ rfl⟩

/-- A text map entry as a list. -/
def entL (p : Nat × ByteArray) : Nat × Bytes := (p.1, p.2.toList)

/-- A text map entry as a `ByteArray`. -/
def entA (p : Nat × Bytes) : Nat × ByteArray := (p.1, p.2.toByteArray)

@[simp] theorem entL_entA (p : Nat × Bytes) : entL (entA p) = p := by simp [entL, entA]
@[simp] theorem entA_entL (p : Nat × ByteArray) : entA (entL p) = p := by simp [entL, entA]

theorem map_entL_entA (l : List (Nat × Bytes)) : (l.map entA).map entL = l := by
  simp [List.map_map, Function.comp_def]

theorem map_entA_entL (l : List (Nat × ByteArray)) : (l.map entL).map entA = l := by
  simp [List.map_map, Function.comp_def]

end BA

namespace Codec

/-- A `ByteArray`, encoded as `bytes` encodes its list. -/
def barr : Codec ByteArray := iso bytes List.toByteArray ByteArray.toList BA.toByteArray_toList

end Codec

namespace BCodec

open Codec

/-- `barr` over `ByteArray`: the payload is cut out with `extract` (no list). -/
def barr : BCodec Codec.barr where
  enc b buf := encNatB b.size buf ++ b
  dec arr i := do
    let (n, j) ← decNatB arr i
    if j + n ≤ arr.size then some (arr.extract j (j + n), j + n) else none
  enc_ok b buf := by
    simp [Codec.barr, Codec.iso, Codec.bytes, encNatB_ok]
  dec_ok arr i hi := by
    have hb := bytes.dec_ok arr i hi
    have hd : (Codec.barr.dec (arr.toList.drop i)) =
        (Codec.bytes.dec (arr.toList.drop i)).map fun (a, r) => (a.toByteArray, r) := rfl
    rw [hd]
    have : (do
        let (n, j) ← decNatB arr i
        if j + n ≤ arr.size then some (arr.extract j (j + n), j + n) else none : Option (ByteArray × Nat)) =
        (bytes.dec arr i).map fun (a, j) => (a.toByteArray, j) := by
      show _ = ((do
        let (n, j) ← decNatB arr i
        if j + n ≤ arr.size then some (sliceList arr j (j + n) [], j + n) else none : Option (Bytes × Nat))).map _
      cases hn : decNatB arr i with
      | none => rfl
      | some p =>
        obtain ⟨n, j⟩ := p
        simp only [Option.bind_eq_bind, Option.bind_some]
        by_cases hj : j + n ≤ arr.size
        · simp only [hj, ↓reduceIte, Option.map_some]
          congr 2
          apply BA.toList_inj
          rw [BA.toList_toByteArray, BA.toList_extract]
          have hji : j ≤ j + n := Nat.le_add_right _ _
          rw [sliceList_eq arr j (j + n) [] hji hj, List.append_nil]
        · simp [hj]
    rw [this]
    exact Agree.map hb fun _ _ hr => Agree.some hr

end BCodec

end Mochi.Impl
