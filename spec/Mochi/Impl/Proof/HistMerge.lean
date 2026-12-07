import Mochi.Lines.Main

/-!
# Merged line histories stay well formed

`Hist` asks of each op only that its own view (the ops in its `past`) is
clean and that the op makes sense there; `SpecDenotes` does not depend on the
order of the ops. So if `C` was made on a view `V` (`Hist (V ++ C)`), and `V`
is part of a well-formed history `H` with unique ids, then `C` can follow `H`
(`hist_merge`). This is what makes the heads of stores built by `mochi`
well-formed histories, whatever the landing order.
-/

namespace Mochi.Impl.Proof

open Mochi.Lines

theorem any_congr_mem {α} {l l' : List α} (h : ∀ x, x ∈ l ↔ x ∈ l') (f : α → Bool) :
    l.any f = l'.any f := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hf⟩ => ⟨x, (h x).1 hx, hf⟩, fun ⟨x, hx, hf⟩ => ⟨x, (h x).2 hx, hf⟩⟩

theorem zombie_congr {l l' : List Op} (h : ∀ x, x ∈ l ↔ x ∈ l') : zombie l = zombie l' := by
  unfold zombie
  rw [any_congr_mem h]
  congr 1
  funext o
  split
  · rw [any_congr_mem h]
    congr 1
    funext p
    split
    · rw [any_congr_mem h]
    · rfl
  · rfl

theorem exec_perm {l l' : List Op} (h : l.Perm l') (d : Doc) : Exec l d ↔ Exec l' d :=
  ⟨fun ⟨s, hs, r⟩ => ⟨s, hs.trans h, r⟩, fun ⟨s, hs, r⟩ => ⟨s, hs.trans h.symm, r⟩⟩

theorem specDenotes_perm {l l' : List Op} (h : l.Perm l') (d : Doc) :
    SpecDenotes l d ↔ SpecDenotes l' d := by
  unfold SpecDenotes
  rw [zombie_congr (fun x => h.mem_iff), exec_perm h]
  simp only [exec_perm h]

theorem ids_nodup_of_hist {ops : List Op} (h : Hist ops) : (ops.map (·.id)).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @snoc ops o d _ hfresh _ _ _ _ ih =>
    rw [List.map_append, List.nodup_append]
    refine ⟨ih, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb e
    rw [List.map_singleton, List.mem_singleton] at hb
    exact hfresh (hb ▸ e ▸ ha)

theorem eq_of_id_eq {L : List Op} (hn : (L.map (·.id)).Nodup) {a b : Op} (ha : a ∈ L) (hb : b ∈ L)
    (he : a.id = b.id) : a = b := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (he ▸ List.mem_map_of_mem h2) hn.1
    · subst h2; exact absurd (he ▸ List.mem_map_of_mem h1) hn.1
    · exact ih hn.2 h1 h2

theorem filter_nodup {L : List Op} (hn : (L.map (·.id)).Nodup) (p : Op → Bool) :
    ((L.filter p).map (·.id)).Nodup :=
  hn.sublist (List.filter_sublist.map _)

/-- **Merge**: `C`, made on a view `V` inside `H`, can follow `H`. -/
theorem hist_merge {H V C : List Op} (hH : Hist H) (hVC : Hist (V ++ C)) (hsub : ∀ o ∈ V, o ∈ H)
    (hfresh : ∀ c ∈ C, c.id ∉ H.map (·.id)) : Hist (H ++ C) := by
  obtain ⟨R, rfl⟩ : ∃ R, C = R.reverse := ⟨C.reverse, by simp⟩
  induction R with
  | nil => simpa using hH
  | cons c R ih =>
    simp only [List.reverse_cons] at hVC hfresh ⊢
    rw [← List.append_assoc] at hVC ⊢
    generalize R.reverse = C at *
    generalize hL : V ++ C ++ [c] = L at hVC
    cases hVC with
    | nil => simp at hL
    | @snoc ops o d hops hof hpast hclos hview hvalid =>
      obtain ⟨rfl, ho⟩ := List.append_inj' hL rfl
      cases ho
      have hHC := ih hops (fun c' hc' => hfresh c' (List.mem_append_left _ hc'))
      have hnH := ids_nodup_of_hist hH
      have hnVC := ids_nodup_of_hist hops
      -- ops of `H ++ C` whose id is in `c.past` are ops of `V ++ C`
      have hin : ∀ p ∈ H ++ C, p.id ∈ c.past → p ∈ V ++ C := by
        intro p hp hpc
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 (hpast _ hpc)
          rcases List.mem_append.1 hq with hq | hq
          · have := eq_of_id_eq hnH (hsub q hq) hp hqe
            exact List.mem_append_left _ (this ▸ hq)
          · exact absurd (hqe ▸ List.mem_map_of_mem hp)
              (hfresh q (List.mem_append_left _ hq))
        · exact List.mem_append_right _ hp
      refine Hist.snoc hHC ?_ ?_ ?_ ?_ hvalid
      · intro hm
        rw [List.map_append] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hfresh c (List.mem_append_right _ (List.mem_singleton_self _)) hm
        · exact hof (by rw [List.map_append]; exact List.mem_append_right _ hm)
      · intro i hi
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hpast i hi)
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_map_of_mem (List.mem_append_left _ (hsub q hq))
        · exact List.mem_map_of_mem (List.mem_append_right _ hq)
      · intro p hp hpc
        exact hclos p (hin p hp hpc) hpc
      · refine (specDenotes_perm ?_ d).1 hview
        apply (List.perm_ext_iff_of_nodup ?_ ?_).2
        · intro x
          simp only [List.mem_filter]
          constructor
          · rintro ⟨hx, hxc⟩
            rcases List.mem_append.1 hx with hx | hx
            · exact ⟨List.mem_append_left _ (hsub x hx), hxc⟩
            · exact ⟨List.mem_append_right _ hx, hxc⟩
          · rintro ⟨hx, hxc⟩
            exact ⟨hin x hx (List.contains_iff_mem.1 hxc), hxc⟩
        · exact List.Pairwise.of_map (·.id) (fun a b h e => h (e ▸ rfl)) (filter_nodup hnVC _)
        · have hnHC := ids_nodup_of_hist hHC
          exact List.Pairwise.of_map (·.id) (fun a b h e => h (e ▸ rfl)) (filter_nodup hnHC _)

/-- **Union**: two well-formed histories that agree on shared ids give a
well-formed history, the second's new ops after the first. -/
theorem hist_union {A B : List Op} (hA : Hist A) (hB : Hist B)
    (hcons : ∀ a ∈ A, ∀ b ∈ B, a.id = b.id → a = b) : Hist (A ++ B.filter (· ∉ A)) := by
  obtain ⟨R, rfl⟩ : ∃ R, B = R.reverse := ⟨B.reverse, by simp⟩
  induction R with
  | nil => simpa using hA
  | cons b R ih =>
    simp only [List.reverse_cons] at hB hcons ⊢
    generalize R.reverse = B' at *
    generalize hL : B' ++ [b] = L at hB
    cases hB with
    | nil => simp at hL
    | @snoc ops o d hops hof hpast hclos hview hvalid =>
      obtain ⟨rfl, ho⟩ := List.append_inj' hL rfl
      cases ho
      have hcons' : ∀ a ∈ A, ∀ q ∈ B', a.id = q.id → a = q :=
        fun a ha q hq => hcons a ha q (List.mem_append_left _ hq)
      have ih' := ih hops hcons'
      rw [List.filter_append]
      by_cases hbA : b ∈ A
      · simpa [hbA] using ih'
      · have hf : [b].filter (· ∉ A) = [b] := by simp [hbA]
        rw [hf, ← List.append_assoc]
        have hnA := ids_nodup_of_hist hA
        have hnB := ids_nodup_of_hist hops
        -- every op of `A ++ B''` named in `b.past` is the op of `B'` with that id
        have hin : ∀ p ∈ A ++ B'.filter (· ∉ A), p.id ∈ b.past → p ∈ B' := by
          intro p hp hpc
          obtain ⟨q, hq, hqe⟩ := List.mem_map.1 (hpast _ hpc)
          rcases List.mem_append.1 hp with hp | hp
          · exact (hcons' p hp q hq hqe.symm) ▸ hq
          · exact (List.mem_filter.1 hp).1
        refine Hist.snoc ih' ?_ ?_ ?_ ?_ hvalid
        · intro hm
          rw [List.map_append] at hm
          rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨a, ha, he⟩ := List.mem_map.1 hm
            exact hbA ((hcons a ha b (List.mem_append_right _ (List.mem_singleton_self _)) he) ▸ ha)
          · obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
            exact hof (he ▸ List.mem_map_of_mem (List.mem_filter.1 hq).1)
        · intro i hi
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hpast i hi)
          by_cases hqA : q ∈ A
          · exact List.mem_map_of_mem (List.mem_append_left _ hqA)
          · exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_filter.2 ⟨hq, by simp [hqA]⟩))
        · intro p hp hpc
          exact hclos p (hin p hp hpc) hpc
        · refine (specDenotes_perm ?_ d).1 hview
          apply (List.perm_ext_iff_of_nodup ?_ ?_).2
          · intro x
            simp only [List.mem_filter]
            constructor
            · rintro ⟨hx, hxc⟩
              by_cases hxA : x ∈ A
              · exact ⟨List.mem_append_left _ hxA, hxc⟩
              · exact ⟨List.mem_append_right _ (List.mem_filter.2 ⟨hx, by simp [hxA]⟩), hxc⟩
            · rintro ⟨hx, hxc⟩
              exact ⟨hin x hx (List.contains_iff_mem.1 hxc), hxc⟩
          · exact List.Pairwise.of_map (·.id) (fun a b h e => h (e ▸ rfl)) (filter_nodup hnB _)
          · exact List.Pairwise.of_map (·.id) (fun a b h e => h (e ▸ rfl))
              (filter_nodup (ids_nodup_of_hist ih') _)

end Mochi.Impl.Proof
