import Mochi.Spec.Version
import Mochi.Impl.Proof.BuiltMain
import Mochi.Impl.CliInv

/-!
# C27: the bases `workspace new --base head` and `refresh` choose are linear

With one head `f` (`headWorkspace`, `refreshOn`), the workspace is based on `f`,
the last landing, which saw all of `main` (`linear_head_one`). With several, a
`merge-heads` change on every head lands first and the workspace is based on
it, which is linear too (`linear_head_merge`). So a change snapshotted on such a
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

theorem linear_head_merge {st st' : State} {ag it : String} {acts : List Action} (h : Built st)
    (hm : doMergeHeads st ag it = .ok (st', acts)) :
    Linear st'.store.repo st.store.repo.main.length := by
  obtain ⟨hi, ho⟩ := built_inv h
  obtain ⟨-, -, s1, -, hs, hl, -, -⟩ := doMergeHeads_eq hm
  obtain ⟨fresh, rfl⟩ := submit_eq hs
  obtain ⟨c, hc, hid, hst⟩ := land_id hl
  let m := (mhObj st ag it).change
  have hcm : c = m := by
    rcases List.mem_append.1 hc with hc | hc
    · exact absurd (by rw [show (mhObj st ag it).change.id = c.id from hid.symm]; exact List.mem_map_of_mem hc) fresh
    · exact List.mem_singleton.1 hc
  subst hcm
  let r1 : Mochi.Repo R := { st.store.repo with store := st.store.repo.store ++ [m] }
  have st1 : Mochi.Step EStore.open_ st.store.repo r1 := .submit m fresh
  have hfr : r1.frontier = st.store.repo.frontier := by
    have hnm : m.id ∉ st.store.repo.main := fun hx => by
      obtain ⟨c', hc', he⟩ := hi.mainIn _ hx
      exact fresh (he ▸ List.mem_map_of_mem hc')
    simp only [Repo.frontier, Repo.landed, r1, List.filter_append]
    simp [hnm]
  have := linear_mergeHeads (inv_step st1 hi) (ordered_step st1 hi ho) (List.mem_append_right _ (List.mem_singleton_self m))
    (by rw [hfr]; rfl)
  rw [hst]
  exact this

end Mochi.Impl.Agent
