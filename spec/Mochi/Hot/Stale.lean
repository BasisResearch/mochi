import Mochi.Impl.Agent.Engine
import Mochi.Spec.Version

/-!
# C27 E1: staleness from a per-key writers index

`staleByH` computes a landing's stale witnesses from the read keys' writers
(`ix`), the positions on `main` (`mpos`) and in the store (`spos`), without a
pass over the store or a reachability search. `staleByH_eq`: for a change
`Based` on `main@n` (`Spec/Version.lean`), it is exactly the engine's
`staleBy`, in the same order.
-/

namespace Mochi.Impl.Agent

open Mochi

/-- Two lists with the same elements, one sorted by `key` (`≤`), the other
strictly, are equal. -/
theorem eq_of_perm_sorted {α} {key : α → Nat} : ∀ {l₁ l₂ : List α},
    l₁.Pairwise (fun a b => key a ≤ key b) → l₂.Pairwise (fun a b => key a < key b) →
    l₁.Perm l₂ → l₁ = l₂
  | [], _, _, _, hp => hp.nil_eq
  | _ :: _, [], _, _, hp => absurd hp.length_eq (by simp)
  | a :: t, b :: u, h1, h2, hp => by
    have hab : a = b := by
      apply Classical.byContradiction
      intro e
      have ha : a ∈ u := (List.mem_cons.1 (hp.mem_iff.1 (by simp))).resolve_left e
      have hb : b ∈ t := (List.mem_cons.1 (hp.mem_iff.2 (by simp))).resolve_left (Ne.symm e)
      have x := List.rel_of_pairwise_cons h2 ha
      have y := List.rel_of_pairwise_cons h1 hb
      omega
    subst hab
    rw [eq_of_perm_sorted h1.of_cons h2.of_cons hp.cons_inv]

theorem mem_ids (L : List ChangeId) (i : ChangeId) :
    i ∈ ((∅ : Std.HashSet ChangeId).insertMany L).toList ↔ i ∈ L := by
  simp [Std.HashSet.mem_toList, Std.HashSet.mem_insertMany_list]

theorem filterMap_congr' {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (by simp),
      filterMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The candidates, sorted by store position, are the store filtered. -/
theorem sorted_candidates {α} {S C : List α} (key : α → Nat)
    (hS : S.Pairwise (fun a b => key a < key b)) (hC : C.Nodup) (Q : α → Bool)
    (hm : ∀ a, a ∈ C ↔ a ∈ S ∧ Q a = true) :
    C.mergeSort (fun a b => decide (key a ≤ key b)) = S.filter Q := by
  have hs : (C.mergeSort fun a b => decide (key a ≤ key b)).Pairwise (fun a b => key a ≤ key b) :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) C).imp (by simp)
  have hf : (S.filter Q).Pairwise (fun a b => key a < key b) := hS.sublist List.filter_sublist
  have hnd : (S.filter Q).Nodup := hf.imp fun h e => by subst e; omega
  refine eq_of_perm_sorted hs hf ((List.mergeSort_perm C _).trans ?_)
  exact (List.perm_ext_iff_of_nodup hC hnd).2 fun a => by rw [hm, List.mem_filter]

/-- The witness of a landed change `c'` against `c`. -/
def witness (c c' : Change R) : Option (ChangeId × List Path) :=
  if c.reads.filter (· ∈ c'.writes) ≠ [] then some (c'.id, c.reads.filter (· ∈ c'.writes)) else none

/-- For a change based on `main@n`, the engine's stale witnesses are the
landings at positions `n` or later that wrote something it read. -/
theorem staleBy_based {S : List (Change R)} {M : List ChangeId} {c : Change R} {n : Nat}
    (hb : Based (⟨S, M⟩ : Mochi.Repo R) c n) (hcM : c.id ∉ M) :
    staleBy S M c = (S.filter fun c' => decide (c'.id ∈ M) && !decide (c'.id ∈ M.take n)).filterMap
      (witness c) := by
  unfold staleBy
  rw [List.filterMap_filter, List.filterMap_filter]
  apply filterMap_congr'
  intro x hx
  by_cases hm : x.id ∈ M
  · have hl : x ∈ (⟨S, M⟩ : Mochi.Repo R).landed := List.mem_filter.2 ⟨hx, by simpa using hm⟩
    have hne : x.id ≠ c.id := fun h => hcM (h ▸ hm)
    have hr : reachB (depPairs S) c.id x.id = false ↔ x.id ∉ M.take n := by
      rw [← hb.2 x hl, inPast_iff_path, ← reachB_iff]; simp
    by_cases ht : x.id ∈ M.take n
    · have : reachB (depPairs S) c.id x.id = true := by
        cases h : reachB (depPairs S) c.id x.id
        · exact absurd ht (hr.1 h)
        · rfl
      simp [hm, ht, this]
    · simp [hm, ht, hr.2 ht, hne, witness]
  · simp [hm]

/-- Staleness from the index: the read keys' writers that landed at `n` or
later, in store order. -/
def staleByH (get : ChangeId → Option (Change R)) (ix : Path → List ChangeId)
    (mpos : ChangeId → Option Nat) (spos : ChangeId → Nat) (n : Nat) (c : Change R) :
    List (ChangeId × List Path) :=
  let ids : Std.HashSet ChangeId := ({} : Std.HashSet ChangeId).insertMany (c.reads.flatMap ix)
  let C := (ids.toList.filterMap get).filter fun c' => (mpos c'.id).any (n ≤ ·)
  (C.mergeSort fun a b => decide (spos a.id ≤ spos b.id)).filterMap (witness c)

theorem staleByH_eq {S : List (Change R)} {M : List ChangeId} {c : Change R} {n : Nat}
    {get : ChangeId → Option (Change R)} {ix : Path → List ChangeId}
    {mpos : ChangeId → Option Nat} {spos : ChangeId → Nat}
    (hget : ∀ i c', get i = some c' ↔ c' ∈ S ∧ c'.id = i)
    (hix : ∀ p i, i ∈ ix p ↔ ∃ c' ∈ S, c'.id = i ∧ p ∈ c'.writes)
    (hmpos : ∀ i, (mpos i).any (n ≤ ·) = true ↔ i ∈ M ∧ i ∉ M.take n)
    (hspos : S.Pairwise (fun a b => spos a.id < spos b.id))
    (hb : Based (⟨S, M⟩ : Mochi.Repo R) c n) (hcM : c.id ∉ M) :
    staleByH get ix mpos spos n c = staleBy S M c := by
  rw [staleBy_based hb hcM]
  let Q0 : Change R → Bool := fun c' => decide (c'.id ∈ M) && !decide (c'.id ∈ M.take n)
  let ov : Change R → Bool := fun c' => decide (c.reads.filter (· ∈ c'.writes) ≠ [])
  have hov : (S.filter Q0).filterMap (witness c) = (S.filter fun c' => Q0 c' && ov c').filterMap (witness c) := by
    rw [List.filterMap_filter, List.filterMap_filter]
    apply filterMap_congr'
    intro x _
    by_cases h : c.reads.filter (· ∈ x.writes) ≠ []
    · have hx : ∃ y, y ∈ c.reads ∧ y ∈ x.writes := by
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h
        exact ⟨y, by simpa using List.mem_filter.1 hy⟩
      simp [ov, hx]
    · simp only [ov, h, decide_false, Bool.and_false]
      simp only [witness, h, ↓reduceIte, ite_self]
  rw [hov]
  unfold staleByH
  dsimp only
  congr 1
  have hid : ∀ i c', get i = some c' → c'.id = i := fun i c' h => ((hget i c').1 h).2
  refine sorted_candidates (fun a => spos a.id) hspos ?_ (fun c' => Q0 c' && ov c') ?_
  · -- the candidates have no repeats
    refine List.Pairwise.sublist List.filter_sublist ?_
    refine List.Pairwise.filterMap (R := fun a b : ChangeId => (a == b) = false) get
      (fun a b hab x hx y hy => ?_) ?_
    · intro e; subst e
      have h1 := hid a x hx; have h2 := hid b x hy
      rw [← h1, h2] at hab; simp at hab
    · exact Std.HashSet.distinct_toList
  · intro a
    simp only [List.mem_filter, List.mem_filterMap, mem_ids, List.mem_flatMap, Bool.and_eq_true, Q0, ov]
    constructor
    · rintro ⟨⟨i, ⟨p, hp, hi⟩, hg⟩, hm⟩
      obtain ⟨haS, rfl⟩ := (hget _ a).1 hg
      obtain ⟨c', hc', he, hw⟩ := (hix p a.id).1 hi
      refine ⟨haS, ?_, ?_⟩
      · simpa using (hmpos a.id).1 hm
      · have := (hget a.id c').2 ⟨hc', he⟩
        rw [hg] at this; cases this
        simp only [decide_eq_true_eq]
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, by simpa using hw⟩)
    · rintro ⟨haS, hq, hr⟩
      simp only [decide_eq_true_eq] at hr
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hr
      obtain ⟨hp, hw⟩ := List.mem_filter.1 hp
      exact ⟨⟨a.id, ⟨p, hp, (hix p a.id).2 ⟨a, haS, rfl, by simpa using hw⟩⟩,
        (hget a.id a).2 ⟨haS, rfl⟩⟩, (hmpos a.id).2 (by simpa using hq)⟩

end Mochi.Impl.Agent
