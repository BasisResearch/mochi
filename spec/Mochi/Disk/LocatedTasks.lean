import Mochi.Disk.LocatedDense

/-!
Hash independent object frames on Lean's existing task pool. Small inputs keep
`locatedFramesD`'s serial path. Tasks retain the shared immutable input and
extract their own frame only while running; collection preserves frame order.
The local client opts in through `FootRead.tablesTasks`, leaving other callers
of the reference scan unchanged.
-/

namespace Mochi.Disk.LocatedTasks
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

@[noinline] def hashLoc (ob : ByteArray) (q : Nat × Nat) : Cli.Hash × Nat × Nat :=
  (Sha256Dense.objHash (ob.extract q.1 (q.1+q.2)),q.1,q.2)

@[noinline] def jobs (ob : ByteArray) (qs : List (Nat × Nat)) : List (Task (Cli.Hash × Nat × Nat)) :=
  qs.map fun q => Task.spawn fun _ => hashLoc ob q

@[noinline] def collect (ts : List (Task (Cli.Hash × Nat × Nat))) : List (Cli.Hash × Nat × Nat) :=
  ts.map Task.get

theorem collect_jobs (ob : ByteArray) (qs : List (Nat × Nat)) :
    collect (jobs ob qs) = qs.map (hashLoc ob) := by
  simp only [collect,jobs,List.map_map,Task.spawn,Task.get]
  rfl

@[noinline] def frames (ob : ByteArray) : List (Cli.Hash × Nat × Nat) :=
  if ob.size < 4*1024*1024 then locatedFramesD ob
  else collect (jobs ob (readLocsB ob 0))

theorem frames_eq_dense (ob : ByteArray) : frames ob = locatedFramesD ob := by
  unfold frames
  split
  · rfl
  · rw [collect_jobs]
    rfl

theorem frames_eq (ob : ByteArray) : frames ob = locatedFrames ob :=
  (frames_eq_dense ob).trans (locatedFramesD_eq ob)

end Mochi.Disk.LocatedTasks
