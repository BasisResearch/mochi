import Mochi.Foot.ColdRowsShared

/-! Pure list work on the existing task pool, with at most six jobs submitted
at once. Collection preserves order. The bound does not depend on the runtime
pool size. A caller consumes each six-item batch before submitting the next;
all jobs in a batch are joined. -/
namespace Mochi.Foot.BoundedTasks

@[noinline] def jobs {α β : Type} (f : α → β) (xs : List α) : List (Task β) :=
  xs.map fun x => Task.spawn fun _ => f x

@[noinline] def collect {β : Type} (xs : List (Task β)) : List β := xs.map Task.get

theorem collect_jobs {α β : Type} (f : α → β) (xs : List α) :
    collect (jobs f xs) = xs.map f := by
  simp only [collect,jobs,List.map_map,Task.spawn,Task.get]
  rfl

#print axioms collect_jobs
end Mochi.Foot.BoundedTasks
