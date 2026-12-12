import MochiMmap.EqSpec

namespace Mochi.Machine.Mmap

/-- The original Lean slice has exactly the machine clamp's natural length. -/
theorem slice_size (m : Mochi.Disk.Mmap) (i n : Nat) :
    (m.slice i n).size = min n (m.model.size-min i m.model.size) := by
  change (m.model.extract i (i+n)).size = _
  rw [←Mochi.Disk.sliceRef_eq]
  unfold Mochi.Disk.sliceRef
  rw [ByteArray.size_extract]
  omega

/-- Every byte of the original slice is its clamped original-model byte. -/
theorem slice_byte (m : Mochi.Disk.Mmap) (i n j : Nat) (hj : j < (m.slice i n).size) :
    m.model[min i m.model.size+j]?.getD 0 = (m.slice i n)[j]?.getD 0 := by
  have heq : m.eqAt i n (m.slice i n) = true := (Mochi.Disk.Mmap.eqAt_iff m i n _).mpr rfl
  exact (eqAt_bytes_iff m i n (m.slice i n) (slice_size m i n)).mp heq j hj

end Mochi.Machine.Mmap
