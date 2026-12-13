import Mochi.Impl.Fast.FrameCheck

/-! Fuse frame parsing with canonical-byte comparison. The existing check first
keeps every payload, then compares them. This consumes one payload at a time.
The separate parse/comparison positions preserve rejection of noncanonical
length encodings as well as torn tails. -/
namespace Mochi.Impl.Fast
open Mochi.Impl

/-- `chunksEqual` fused with `readFramesB`, without retaining the payload list. -/
def checkFramesFrom (arr : ByteArray) (parsePos comparePos : Nat) : Bool :=
  match h : unframeB arr parsePos with
  | some (payload, nextPos) =>
    have := unframeB_lt h
    let part := framesB [payload]
    eqB (arr.extract comparePos (comparePos + part.size)) part &&
      checkFramesFrom arr nextPos (comparePos + part.size)
  | none => comparePos == arr.size
termination_by arr.size - parsePos

theorem streamFrames_some {arr : ByteArray} {i k : Nat} {p : ByteArray}
    (h : unframeB arr i = some (p, k)) :
    (readFramesB arr i).1 = p :: (readFramesB arr k).1 := by
  rw [readFramesB]
  split
  · rename_i p' k' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem streamFrames_none {arr : ByteArray} {i : Nat} (h : unframeB arr i = none) :
    (readFramesB arr i).1 = [] := by
  rw [readFramesB]
  split
  · rename_i p k h'
    rw [h] at h'
    cases h'
  · rfl

theorem checkFrames_some {arr : ByteArray} {i j k : Nat} {p : ByteArray}
    (h : unframeB arr i = some (p, k)) :
    checkFramesFrom arr i j = (eqB (arr.extract j (j + (framesB [p]).size)) (framesB [p]) &&
      checkFramesFrom arr k (j + (framesB [p]).size)) := by
  rw [checkFramesFrom]
  split
  · rename_i p' k' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem checkFrames_none {arr : ByteArray} {i j : Nat} (h : unframeB arr i = none) :
    checkFramesFrom arr i j = (j == arr.size) := by
  rw [checkFramesFrom]
  split
  · rename_i p k h'
    rw [h] at h'
    cases h'
  · rfl

theorem checkFramesFrom_eq (arr : ByteArray) (parsePos comparePos : Nat) :
    checkFramesFrom arr parsePos comparePos =
      chunksEqual arr (fun part => framesB [part]) comparePos (readFramesB arr parsePos).1 := by
  cases h : unframeB arr parsePos with
  | none => rw [checkFrames_none h, streamFrames_none h]; rfl
  | some pk =>
    obtain ⟨payload, nextPos⟩ := pk
    have := unframeB_lt h
    rw [checkFrames_some h, streamFrames_some h, chunksEqual, checkFramesFrom_eq]
termination_by arr.size - parsePos
decreasing_by omega

def validStream (arr : ByteArray) : Bool := checkFramesFrom arr 0 0

/-- Every byte string has exactly the original canonical-frame verdict. -/
theorem validStream_eq (arr : ByteArray) : validStream arr = validB arr := by
  rw [validB_eq_parts]
  exact checkFramesFrom_eq arr 0 0

#print axioms validStream_eq
end Mochi.Impl.Fast
