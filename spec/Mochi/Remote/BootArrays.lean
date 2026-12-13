import Mochi.Remote.BootT

namespace Mochi.Remote
open Mochi.Impl Mochi.Impl.Fast Mochi.Crash

def SnapT.bootArrays (ob lb : ByteArray) : SnapT :=
  ⟨Thunk.pure ob, .empty, lb, FState.loadB ob lb⟩

theorem SnapT.bootArrays_eq (ob lb : ByteArray) :
    SnapT.bootArrays ob lb = SnapT.boot ob.toList lb.toList := by
  rw [SnapT.boot_eq_bootB]
  simp only [SnapT.bootArrays, SnapT.bootB, toByteArray_toList]

/-- Only the clean, valid fast path is selected. The recovery path is unchanged. -/
def fastBootArrays (ob lb : ByteArray) : Ret → Option DStateT
  | .enoent =>
    if validB ob && validB lb then
      let S := SnapT.bootArrays ob lb
      some (.pub S (.wal (.serve ob.size lb.size) (some S) none false))
    else none
  | _ => none

theorem fastBootArrays_eq (ob lb : ByteArray) (dirty : Ret) :
    fastBootArrays ob lb dirty =
      match fastOKB (some ob.toList) (some lb.toList) dirty with
      | some (co, cl) => fastBootNext (.wal (.fastRec co cl) none none false)
      | none => none := by
  cases dirty <;>
    simp only [fastBootArrays, fastOKB, toByteArray_toList, fastBootNext,
      SnapT.bootArrays_eq]
  split <;> simp only [BA.length_toList] <;> rfl

/-- The selected result is exactly the old clean-boot continuation. -/
theorem fastBootArrays_sound (mk : Nat → ReqB → SnapT → Plan)
    (ob lb : ByteArray) (dirty : Ret) (k : DStateT)
    (h : fastBootArrays ob lb dirty = some k) :
    ∃ co cl, fastOKB (some ob.toList) (some lb.toList) dirty = some (co, cl) ∧
      ∃ obs, dNextT mk (.wal (.fastRec co cl) none none false) = .emit obs k := by
  rw [fastBootArrays_eq] at h
  cases hf : fastOKB (some ob.toList) (some lb.toList) dirty with
  | none => simp only [hf] at h; cases h
  | some pair =>
    rcases pair with ⟨co, cl⟩
    simp only [hf] at h
    exact ⟨co, cl, rfl, fastBootNext_sound mk h⟩

/-- The same dirty-file read leads to the same skipped recovered observation. -/
theorem fastBootArrays_follows (mk : Nat → ReqB → SnapT → Plan)
    (ob lb : ByteArray) (dirty : Ret) (k : DStateT)
    (h : fastBootArrays ob lb dirty = some k) :
    ∃ j, dNextT mk (.wal (.bootD (some ob.toList) (some lb.toList)) none none false) =
        .call (.read dirtyF) j ∧ ∃ obs, dNextT mk (j dirty) = .emit obs k := by
  obtain ⟨co, cl, hf, obs, ho⟩ := fastBootArrays_sound mk ob lb dirty k h
  rw [fastOKB_eq] at hf
  let j := fun r => DStateT.wal
    (match fastOK (some ob.toList) (some lb.toList) r with
     | some (co, cl) => .fastRec co cl
     | none => .mkdirS) none none false
  refine ⟨j, rfl, obs, ?_⟩
  simpa only [j, hf] using ho

theorem fastBootArrays_dirty (ob lb : ByteArray) (dirty : Ret) (h : dirty ≠ .enoent) :
    fastBootArrays ob lb dirty = none := by
  cases dirty <;> first | rfl | exact False.elim (h rfl)

#print axioms SnapT.bootArrays_eq
#print axioms fastBootArrays_eq
#print axioms fastBootArrays_sound
#print axioms fastBootArrays_follows
#print axioms fastBootArrays_dirty
end Mochi.Remote
