import Mochi.Disk.IxFmt

/-!
# C27 S1 M2: a change object decoded from its bytes, without lists

`changeAtM` decodes the object through `cobjC.decode` on a `List UInt8` (32
bytes of memory per byte of object). `decodeB` decodes the copied slice in place
with the existing `cobjB` (a `BCodec` agreeing with `cobjC`), and
`decodeB_eq` proves it is `cobjC.decode` of the same bytes, so `changeAtMB`
is `changeAtM` (`changeAtMB_eq`) and, through it, the loaded state's change.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Codec

/-- Decode a whole `ByteArray` with a `BCodec`: the value when it uses every byte. -/
def decodeB {α : Type} {c : Codec α} (bc : BCodec c) (arr : ByteArray) : Option α :=
  match bc.dec arr 0 with
  | some (a, k) => if k == arr.size then some a else none
  | none => none

theorem decodeB_eq {α : Type} {c : Codec α} (bc : BCodec c) (arr : ByteArray) :
    decodeB bc arr = c.decode arr.toList := by
  obtain ⟨h1, h2⟩ := bc.dec_ok arr 0 (Nat.zero_le _)
  rw [List.drop_zero] at h1 h2
  unfold decodeB Codec.decode
  rw [h1]
  cases hc : c.dec arr.toList with
  | none => rfl
  | some p =>
    obtain ⟨a, r⟩ := p
    have hs : r <:+ arr.toList := h2 _ hc
    have hl : r.length ≤ arr.size := by
      have := hs.length_le
      have e : arr.size = arr.toList.length := by simp [BA.toList_eq]
      omega
    simp only [Option.map_some]
    cases r with
    | nil => simp
    | cons x r =>
      simp only [List.length_cons] at hl ⊢
      have : (arr.size - (r.length + 1) == arr.size) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp [this]

/-- **One change through the mapped files**, decoded without lists. -/
def changeAtMB (om xm : Mmap) (i : ChangeId) : Option CObj :=
  (scanIx (cellM xm) i 0 (xm.u64 8 / 3)).bind fun p => decodeB cobjB (om.slice p.1 p.2)

theorem changeAtMB_eq (om xm : Mmap) (i : ChangeId) : changeAtMB om xm i = changeAtM om xm i := by
  unfold changeAtMB changeAtM
  cases scanIx (cellM xm) i 0 (xm.u64 8 / 3) with
  | none => rfl
  | some p => exact decodeB_eq cobjB _

end Mochi.Disk
