import Mochi.Foot.TreeQueryRecent
import Mochi.Foot.SnapshotDense

/-! Reuse the dense line-snapshot producer already used by the mapped daemon.
Only eight recent dependency schedules may remain cached. All other targets
use that producer's checked fallback. Its unconditional fold lemmas preserve
the old query reader, without a new agreement or well-formedness premise. -/
namespace Mochi.Foot.TreeQueryDenseLines
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

abbrev Work := Option (List (Nat × List Nat))

def schedules (cache : KeyCache) (R : Rd) : Thunk (Std.HashMap Nat (Thunk Work)) :=
  Thunk.mk fun _ => KeyEnv.buildMap
    (fun n => some (Thunk.mk fun _ => SnapshotDense.schedule cache R n))
    (R.main.toList.reverse.take 8)

def schedule (cache : KeyCache) (R : Rd) (memo : Thunk (Std.HashMap Nat (Thunk Work)))
    (n : Nat) : Work :=
  match memo.get[n]? with
  | some t => t.get
  | none => SnapshotDense.schedule cache R n

theorem schedule_eq (cache : KeyCache) (R : Rd) (n : Nat) :
    schedule cache R (schedules cache R) n = SnapshotDense.schedule cache R n := by
  let get := fun i => some (Thunk.mk fun _ => SnapshotDense.schedule cache R i)
  let m := KeyEnv.buildMap get (R.main.toList.reverse.take 8)
  have h := KeyEnv.buildMap_inv get (R.main.toList.reverse.take 8) {}
    (fun _ => .inl (by simp)) n
  change m[n]? = none ∨ m[n]? = get n at h
  change (match m[n]? with | some t => t.get | none => SnapshotDense.schedule cache R n) = _
  rcases h with h | h
  · rw [h]
  · rw [h]; rfl

theorem line_eq (cache : KeyCache) (R : Rd) (n : Nat) (k : String) (ks : List String) :
    FRC.lines (SnapshotDense.run cache R n (schedule cache R (schedules cache R) n) (k::ks)).value =
      (snapshotMapKeys cache R (k::ks)).getD n (FRC.empty (k::ks)) := by
  rw [schedule_eq,SnapshotDense.run_schedule_eq,SnapshotJoinMemo.tableAt_get]
  exact SnapshotJoinMemo.table_get cache R k ks n

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := TreeHeadMemo.reader cache R
  let memo := schedules cache R
  {R with snap := fun i p => if R.main.contains i then match p with
    | [] => Q.snap i []
    | k::ks => FRC.lines (SnapshotDense.run cache R i (schedule cache R memo i) (k::ks)).value
    else R.snap i p}

theorem reader_eq (cache : KeyCache) (R : Rd) : reader cache R = SnapshotJoinMemo.reader cache R := by
  unfold reader SnapshotJoinMemo.reader
  dsimp only
  congr 1
  funext i p
  by_cases hm : R.main.contains i = true
  · simp only [hm,ite_true]
    cases p with
    | nil => rfl
    | cons k ks =>
      dsimp only
      rw [schedule_eq,SnapshotDense.run_schedule_eq]
  · simp only [hm,Bool.false_eq_true,ite_false]

@[csimp] theorem reader_eq_dense : @SnapshotJoinMemo.reader = @reader := by
  funext cache R
  exact (reader_eq cache R).symm

#print axioms schedule_eq
#print axioms line_eq
#print axioms reader_eq
#print axioms reader_eq_dense
end Mochi.Foot.TreeQueryDenseLines
