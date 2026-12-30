import Mochi.Forge.Repo

/-!
# C27: a built store writes only the tree and files

`Shaped s`: every path a stored change writes is the tree (`treePath`) or a
file (`fileKey f`). `built_shaped`: every store built by `mochi` commands is
shaped (snapshots by `BuiltSnap.snapshot_shape`; `merge` leaves the store
alone; `merge heads` by `settle_shape`). The landing report reads a written path's
cleanliness off the head (`Agent.headClean`); with `Shaped` it only ever asks
about the tree and files, where the forge's `Faithful` relates the fast head to
the reference content.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli BuiltInv BuiltMain

def Shaped (s : EStore) : Prop :=
  ∀ c ∈ s.repo.store, ∀ p ∈ c.writes, p = [] ∨ ∃ f, p = fileKey f

theorem shaped_init : Shaped EStore.init := fun _ h => absurd h List.not_mem_nil

theorem shaped_submit {s s' : EStore} (hs : Shaped s) {c : Change R} (h : s.submit c = some s')
    (hc : ∀ p ∈ c.writes, p = [] ∨ ∃ f, p = fileKey f) : Shaped s' := by
  obtain ⟨-, rfl⟩ := submit_eq h
  intro c' hc'
  rcases List.mem_append.1 hc' with hc' | hc'
  · exact hs c' hc'
  · rw [List.mem_singleton.1 hc']; exact hc

theorem shaped_land {s s' : EStore} (hs : Shaped s) {i : ChangeId} (h : s.land i = some s') : Shaped s' := by
  obtain ⟨c, -, -, -, rfl⟩ := land_eq h
  exact hs

theorem built_shaped {st : State} (h : Built st) : Shaped st.store := by
  induction h with
  | empty => exact shaped_init
  | snapshot hb hW hs ih =>
    have G := Forge.Repo.built_good hb
    rcases doSnapshotFolded_cases hs with ⟨_, s1, hs1, hl⟩ | ⟨i, _, hi, hs1⟩
    · exact shaped_land (shaped_submit ih hs1
        (BuiltSnap.snapshotM_shape (ok_of_good G _) hW _ _ _ _ _)) hl
    · exact shaped_submit ih hs1 (BuiltSnap.snapshotM_shape (change_ok_of_good G hi _) hW _ _ _ _ _)
  | merge _ hl ih => exact shaped_land ih hl
  | mergeHeads hb hm ih =>
    obtain ⟨-, -, s1, -, hs, hl, -, -⟩ := doMergeHeads_eq hm
    exact shaped_land (shaped_submit ih hs (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact SettleProof.settle_shape (ok_of_good (Forge.Repo.built_good hb) _) _ e he)) hl
  | chmods _ hm ih =>
    -- every edit of a mode change is at the tree path (C27-R-modes-land)
    obtain ⟨-, -, s1, -, hs, hl, -, -⟩ := doChmods_eq hm
    refine shaped_land (shaped_submit ih hs (fun p hp => Or.inl ?_)) hl
    simp only [Change.writes, BuiltMain.chObj, List.map_map, List.mem_map] at hp
    obtain ⟨x, -, hx⟩ := hp
    exact hx.symm

end Mochi.Impl.Agent
