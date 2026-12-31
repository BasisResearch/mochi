import Mochi.Spec.Version
import Mochi.Impl.Proof.BuiltMain
import Mochi.Impl.CliInv

/-!
# C27: the bases `workspace new --base head` and `refresh` choose are linear

With one head `f` (`headWorkspace`, `refreshOn`), the workspace is based on `f`,
the last landing, which saw all of `main` (`linear_head_one`). So a change snapshotted on such a
base is `Based` (`based_of_linear`), and its landing's flags are the version
check (`stale_iff_version`, `conflicted_iff_version`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli BuiltInv BuiltMain

theorem built_inv {st : State} (h : Built st) : st.store.repo.Inv ∧ st.store.repo.Ordered := by
  have hr := EStore.repo_run (built_run h)
  exact ⟨inv_run hr inv_empty, ordered_run hr inv_empty ordered_empty⟩

theorem frontier_repo (st : State) : st.frontier = st.store.repo.frontier := rfl

theorem linear_head_one {st : State} (h : Built st) {f : ChangeId} (hf : st.frontier = [f]) :
    Linear st.store.repo (st.store.repo.main.length - 1) :=
  linear_frontier (built_inv h).1 (built_inv h).2 (by rw [← frontier_repo]; exact hf)

theorem land_id {s s' : EStore} {i : ChangeId} (h : s.land i = some s') :
    ∃ c ∈ s.repo.store, c.id = i ∧ s' = s.landC c := by
  unfold EStore.land EStore.find at h
  split at h
  · cases h
  · next c hc =>
    split at h
    · cases h
      exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, rfl⟩
    · cases h

end Mochi.Impl.Agent
