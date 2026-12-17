import Mochi.Foot.RefreshCached

/-! File memoization also needs to retain the tree used to find those files.
Both caches contain the original reader's values, for arbitrary readers. -/
namespace Mochi.Foot.SnapshotRootMemo
open Mochi Mochi.Impl Mochi.Impl.Fast

@[noinline] def head (R : Rd) : Rd :=
  let root := Thunk.mk fun _ => R.head treePath
  {R with head := fun p => if p = treePath then root.get else R.head p}

theorem head_eq (R : Rd) : head R = R := by
  have he : (fun p => if p = treePath then (Thunk.mk fun _ => R.head treePath).get else R.head p) = R.head := by
    funext p
    by_cases hp : p = treePath <;> simp [hp,Thunk.get]
  change {R with head := _} = R
  rw [he]

@[noinline] def snapshot (R : Rd) (c : ChangeId) : Rd :=
  let Q := memoHeads (head {R with head := R.snap c})
  {R with snap := fun i => if i == c then Q.head else R.snap i}

theorem snapshot_eq (R : Rd) (c : ChangeId) : snapshot R c = R := by
  unfold snapshot
  rw [head_eq,memoHeads_eq]
  have he : (fun i => if i == c then R.snap c else R.snap i) = R.snap := by
    funext i
    by_cases hi : i = c <;> simp [hi]
  change {R with snap := _} = R
  rw [he]

#print axioms head_eq
#print axioms snapshot_eq
end Mochi.Foot.SnapshotRootMemo
