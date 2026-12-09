import Mochi.Impl.Agent.Shaped
import Mochi.Impl.Agent.Cli
import Mochi.Forge.Api

/-!
# C27: the landing report from the loaded state

`headClean_iff`: on a store whose fast state is related to the reference
store (`FState.Inv`, `SRel`), the head's content at the tree or at a file is
clean exactly when `headClean` says so. With `Shaped` (every written path is
one of those), a landing's conflicted paths are read off the head after it,
with no replay of the store.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo BuiltInv

theorem headClean_iff {st : FState} (I : st.Inv) {s : EStore} (hr : st.SRel s) (G : Good s) {p : Path}
    (hp : p = [] ∨ ∃ f, p = fileKey f) :
    headClean st p = true ↔ (repoRegistry.kindOf p).Clean (s.repo.content p) := by
  have F := Api.faithful_ofF I hr
  rcases hp with rfl | ⟨f, rfl⟩
  · have ht : (st.head.get treePath).treeOps.toList = (s.head.get treePath).asTree.ops := F.tree
    show (TreeK.flatten ⟨(st.head.get treePath).treeOps.toList⟩).isSome = true ↔
      TreeK.TGraph.Clean (s.repo.content [])
    rw [ht]
    constructor
    · intro h
      obtain ⟨t, ht'⟩ := Option.isSome_iff_exists.1 h
      exact ⟨_, EStore.head_tree_flatten G.run ht'⟩
    · rintro ⟨t, hd⟩
      rw [← EStore.head_eq_content G.run] at hd
      obtain ⟨t', h', -⟩ := TreeK.flatten_complete ((TreeK.denotes_iff _ _).1 hd)
      exact Option.isSome_iff_exists.2 ⟨t', h'⟩
  · have hd : (Api.Src.ofF st).doc f = FL.flatten st.env (st.head.get (fileKey f)).asLines := rfl
    show (FL.flatten st.env (st.head.get (fileKey f)).asLines).isSome = true ↔
      Store.Graggle.Clean (s.repo.content (fileKey f))
    rw [← hd, Option.isSome_iff_ne_none, Ne, doc_none G F f, Classical.not_not]

theorem changeOf_eq (st : FState) (cid : ChangeId) : changeOf st cid = (storeOf st).find? (·.id == cid) := by
  unfold changeOf storeOf storeOfF
  rw [← List.map_filterMap, List.find?_map]
  rfl

theorem staleByF_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) : staleByF S M c = staleBy S M c := by
  simp only [staleByF, staleBy]
  congr 1; funext c'
  have hc : (c.reads.filter (· ∈ c'.writes) ≠ [] ∧ c'.id ≠ c.id ∧ reachB (depPairs S) c.id c'.id = false) ↔
      (c'.id ≠ c.id ∧ reachB (depPairs S) c.id c'.id = false ∧ c.reads.filter (· ∈ c'.writes) ≠ []) :=
    ⟨fun ⟨a, b, d⟩ => ⟨b, d, a⟩, fun ⟨b, d, a⟩ => ⟨a, b, d⟩⟩
  by_cases h : c'.id ≠ c.id ∧ reachB (depPairs S) c.id c'.id = false ∧ c.reads.filter (· ∈ c'.writes) ≠ []
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]

theorem depPairs_thin (S : List (Change R)) : depPairs (S.map Thin.thin) = depPairs S := by
  simp only [depPairs, List.flatMap_map]; rfl

/-- Staleness reads ids, dependencies, reads and writes: no op's past. -/
theorem staleBy_thin (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleBy (S.map Thin.thin) M (Thin.thin c) = staleBy S M c := by
  simp only [staleBy, depPairs_thin, List.filter_map, List.filterMap_map, Function.comp_def,
    Thin.writes_thin]
  rfl

theorem twin_inv {fd rd : Disk} (h : Twin fd rd) : TwinInv fd rd := by
  induction h with
  | init fd rd => exact twinInv_init fd rd
  | cmd c files _ hf hr ih => exact (twinStep ih c files hf hr).2

end Mochi.Impl.Agent
