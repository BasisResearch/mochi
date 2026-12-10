import Mochi.Impl.Fast.LoadB

/-!
# C27 S1: read-only file mappings

`Mmap` is a file mapped read-only by the C shim `c/mochi_mmap.c` (trusted,
`docs/TCB.md`). Logically a mapping is its bytes, `Mmap.model`; each accessor
is an `@[extern]` definition whose Lean body is its meaning over those bytes, and
the shim's contract is to return exactly that value. So every read written with
these accessors is, by definition, the same read over `model m`, and is proved
equal to the spec read over the file's bytes from there.

Offsets are `Nat`: the shim treats a number too big for a machine word as past
the end of any file, which is what the bodies say.
-/

namespace Mochi.Disk

private opaque MmapPointed : NonemptyType

/-- A file mapped read-only. -/
def Mmap : Type := MmapPointed.type

instance : Nonempty Mmap := MmapPointed.property

/-- The mapped file's bytes, as they were when it was opened (a copy: tests only). -/
@[extern "mochi_mmap_model"] opaque Mmap.model (m : @& Mmap) : ByteArray

/-- Map a file read-only. Trusted: `model` of the result is the file's bytes. -/
@[extern "mochi_mmap_open"] opaque Mmap.open (path : @& String) : IO Mmap

/-- Little-endian number of a list of bytes. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- The little-endian u64 at `i`, 0 when `[i, i+8)` is not inside `B`. -/
def rdU64 (B : ByteArray) (i : Nat) : Nat :=
  if i + 8 ≤ B.size then leNat (B.extract i (i + 8)).toList else 0

@[extern "mochi_mmap_size"] def Mmap.size (m : @& Mmap) : Nat := m.model.size

@[extern "mochi_mmap_u8"] def Mmap.u8 (m : @& Mmap) (i : @& Nat) : UInt8 := m.model[i]?.getD 0

@[extern "mochi_mmap_u64"] def Mmap.u64 (m : @& Mmap) (i : @& Nat) : Nat := rdU64 m.model i

/-- The bytes `[i, i+n)`, clamped to the file: the only copy out of a mapping. -/
@[extern "mochi_mmap_slice"] def Mmap.slice (m : @& Mmap) (i n : @& Nat) : ByteArray :=
  m.model.extract i (i + n)

/-- Are the bytes `[i, i+n)` (clamped) `b`, compared in place. -/
@[extern "mochi_mmap_eq"] def Mmap.eqAt (m : @& Mmap) (i n : @& Nat) (b : @& ByteArray) : Bool :=
  (m.model.extract i (i + n)).toList == b.toList

theorem Mmap.eqAt_iff (m : Mmap) (i n : Nat) (b : ByteArray) :
    m.eqAt i n b = true ↔ m.slice i n = b := by
  unfold Mmap.eqAt Mmap.slice
  rw [beq_iff_eq, Mochi.Impl.Fast.ByteArray.eq_iff_toList]

/-- `extract i (i+n)` with its bounds clamped to the array first: the same bytes
(`sliceRef_eq`), and computable by Lean's runtime for any `i`, `n` (its
`ByteArray.extract` panics on offsets that are not machine words). The shim's
test compares against this. -/
def sliceRef (B : ByteArray) (i n : Nat) : ByteArray :=
  let a := min i B.size
  B.extract a (a + min n (B.size - a))

theorem sliceRef_eq (B : ByteArray) (i n : Nat) : sliceRef B i n = B.extract i (i + n) := by
  rw [Mochi.Impl.Fast.ByteArray.eq_iff_toList]
  unfold sliceRef
  simp only [Mochi.Impl.BA.toList_extract, Nat.add_sub_cancel_left]
  have hs : B.size = B.toList.length := by simp [Mochi.Impl.BA.toList_eq]
  by_cases h : i ≤ B.size
  · rw [Nat.min_eq_left h]
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hk : k < n
    · by_cases hk2 : k < B.size - i
      · simp [hk, hk2, Nat.lt_min.2 ⟨hk, hk2⟩]
      · have : ¬ k < min n (B.size - i) := by omega
        simp only [this, ↓reduceIte, hk]
        symm; apply List.getElem?_eq_none; omega
    · have : ¬ k < min n (B.size - i) := by omega
      simp [this, hk]
  · rw [Nat.min_eq_right (by omega)]
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp

/-! ## Little-endian numbers -/

/-- `n` as `m` little-endian bytes (its value mod `256^m`). -/
def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | m + 1, n => (n % 256).toUInt8 :: digits m (n / 256)

theorem digits_length : ∀ m n, (digits m n).length = m
  | 0, _ => rfl
  | m + 1, n => by simp [digits, digits_length m]

theorem leNat_digits : ∀ m n, leNat (digits m n) = n % 256 ^ m
  | 0, n => by simp [digits, leNat, Nat.mod_one]
  | m + 1, n => by
    simp only [digits, leNat, leNat_digits m]
    have h1 : ((n % 256).toUInt8).toNat = n % 256 := by
      simp [Nat.toUInt8]
    rw [h1, Nat.pow_succ, Nat.mul_comm (256 ^ m) 256, Nat.mod_mul]

theorem leNat_lt : ∀ l : List UInt8, leNat l < 256 ^ l.length
  | [] => by simp [leNat]
  | b :: bs => by
    have := leNat_lt bs
    have hb := b.toNat_lt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    have : 256 * leNat bs + 256 ≤ 256 ^ bs.length * 256 := by
      rw [Nat.mul_comm (256 ^ bs.length)]; omega
    omega

end Mochi.Disk
