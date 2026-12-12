import MochiMmap.Canary

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

theorem canary_raw_non_fs (fsBase : BitVec 64) (bytes : List UInt8)
    (hhead : bytes.head? ≠ some 0x64) : Encoding.canaryRaw fsBase bytes = none := by
  unfold Encoding.canaryRaw
  split <;> simp_all

theorem decodeG_non_fs (fsBase : BitVec 64) (pc : Int64) (bytes : List UInt8)
    (hhead : bytes.head? ≠ some 0x64) :
    Encoding.decodeG fsBase pc bytes = Encoding.decodeF pc bytes := by
  rw [Encoding.decodeG]
  cases h : Encoding.decodeF pc bytes with
  | none => exact canary_raw_non_fs fsBase bytes hhead
  | some decoded => rfl

theorem exactG_non_fs (fsBase : BitVec 64) (pc : Int64) (bytes : List UInt8)
    (hhead : bytes.head? ≠ some 0x64) :
    exactWith (Encoding.decodeG fsBase) pc bytes = exactWith Encoding.decodeF pc bytes := by
  simp only [exactWith,decodeG_non_fs fsBase pc bytes hhead]

theorem fetchAuxG_non_fs (fsBase : BitVec 64) (read : Nat → Option UInt8) (pc : Int64)
    (fuel : Nat) (bytes : List UInt8) (hfirst : read 0 ≠ some 0x64)
    (hhead : bytes.head? ≠ some 0x64) :
    fetchAuxWith (Encoding.decodeG fsBase) read pc fuel bytes =
      fetchAuxWith Encoding.decodeF read pc fuel bytes := by
  induction fuel generalizing bytes with
  | zero => simp only [fetchAuxWith,exactG_non_fs fsBase pc bytes hhead]
  | succ n ih =>
    simp only [fetchAuxWith,exactG_non_fs fsBase pc bytes hhead]
    cases hd : exactWith Encoding.decodeF pc bytes with
    | some decoded => rfl
    | none =>
      cases hr : read bytes.length with
      | none => rfl
      | some byte =>
        apply ih
        cases bytes with
        | nil =>
          simp only [List.nil_append,List.head?_cons,ne_eq,Option.some.injEq]
          intro heq
          apply hfirst
          simpa only [List.length_nil,heq] using hr
        | cons first rest =>
          simpa only [List.cons_append,List.head?_cons] using hhead

/-- Every non-FS instruction fetch retains the complete earlier engine. -/
theorem fetchG_non_fs (fsBase : BitVec 64) (mem : DataMem) (pc : Int64)
    (hfirst : mem.get? pc.toBitVec ≠ some 0x64) :
    fetchG fsBase mem pc = fetchF mem pc := by
  unfold fetchG fetchF fetchWith
  apply fetchAuxG_non_fs fsBase _ pc 15 []
  · simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using hfirst
  · simp

end Mochi.Machine.Mmap
