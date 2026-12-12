import MochiMmap.EqCases

namespace Mochi.Machine.Mmap

theorem extract_eq_bytes (A B : ByteArray) (start len : Nat)
    (hfit : start+len ≤ A.size) (hsize : B.size = len) :
    A.extract start (start+len) = B ↔
      ∀ j, j < len → (A[start+j]?.getD 0) = (B[j]?.getD 0) := by
  have hlen : (A.extract start (start+len)).size = len := by
    rw [ByteArray.size_extract]
    omega
  constructor
  · intro h j hj
    have ha : start+j < A.size := by omega
    have hb : j < B.size := by omega
    have he : j < (A.extract start (start+len)).size := by omega
    have hv := congrArg (fun C : ByteArray => C[j]?.getD 0) h
    rw [getElem?_pos (A.extract start (start+len)) j he] at hv
    simpa [getElem?_pos, ha, hb, ByteArray.getElem_extract] using hv
  · intro h
    apply ByteArray.ext_getElem (hlen.trans hsize.symm)
    intro j he hb
    have hj : j < len := by omega
    have ha : start+j < A.size := by omega
    have hv := h j hj
    simpa [getElem?_pos, ha, hb, ByteArray.getElem_extract] using hv

theorem eqAt_bytes_iff (m : Mochi.Disk.Mmap) (i n : Nat) (B : ByteArray)
    (hsize : B.size = min n (m.model.size-min i m.model.size)) :
    m.eqAt i n B = true ↔ ∀ j, j < B.size →
      m.model[min i m.model.size+j]?.getD 0 = B[j]?.getD 0 := by
  rw [Mochi.Disk.Mmap.eqAt_iff]
  change m.model.extract i (i+n) = B ↔ _
  rw [←Mochi.Disk.sliceRef_eq]
  unfold Mochi.Disk.sliceRef
  rw [extract_eq_bytes m.model B (min i m.model.size)
    (min n (m.model.size-min i m.model.size)) (by omega) hsize]
  simp only [hsize]

end Mochi.Machine.Mmap
