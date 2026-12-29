import Mochi.Hot.Stale
import Mochi.Impl.Agent.Cli
import Mochi.Impl.Agent.TopWriters

/-!
# A landing's stale witnesses from the index, for any base and any `main`

`staleByG get ix Q spos c` takes the candidates from the index (the writers of
what `c` read), keeps those that satisfy `Q`, and expands only them;
`staleByG_eq`: it is the store filtered by `Q`, then the witnesses. `staleByF`
is that with `Q` = "landed, not `c`, not in `c`'s past" (`staleByF_filter`).

`staleIxG` is the instance with the past taken by reachability over a given
edge list, which is what the scanning fallback already computed. It needs no
position on `main` and no causal cut, so it is the one narrow that serves every
landing.

These live here rather than in `Hot/StaleG.lean` so that `Hot/Report.lean` can
use them: `StaleG` imports `Report`, not the other way about, and the narrow is
wanted on both sides of that edge.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-! ## Candidates from the index -/

/-- The stale witnesses of `c` among the changes the index lists as writers of
what `c` read and that satisfy `Q`, in store order. -/
def staleByG (get : ChangeId → Option (Change R)) (ix : Path → List ChangeId)
    (Q : ChangeId → Bool) (spos : ChangeId → Nat) (c : Change R) : List (ChangeId × List Path) :=
  let ids : Std.HashSet ChangeId := ({} : Std.HashSet ChangeId).insertMany (c.reads.flatMap ix)
  let C := (ids.toList.filter Q).filterMap get
  (C.mergeSort fun a b => decide (spos a.id ≤ spos b.id)).filterMap (witness c)

theorem staleByG_eq {S : List (Change R)} {c : Change R}
    {get : ChangeId → Option (Change R)} {ix : Path → List ChangeId}
    {spos : ChangeId → Nat} (Q : ChangeId → Bool)
    (hget : ∀ i c', get i = some c' ↔ c' ∈ S ∧ c'.id = i)
    (hix : ∀ p i, i ∈ ix p ↔ ∃ c' ∈ S, c'.id = i ∧ p ∈ c'.writes)
    (hspos : S.Pairwise (fun a b => spos a.id < spos b.id)) :
    staleByG get ix Q spos c = (S.filter fun c' => Q c'.id).filterMap (witness c) := by
  let ov : Change R → Bool := fun c' => decide (c.reads.filter (· ∈ c'.writes) ≠ [])
  have hov : (S.filter fun c' => Q c'.id).filterMap (witness c) =
      (S.filter fun c' => Q c'.id && ov c').filterMap (witness c) := by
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
  unfold staleByG
  dsimp only
  congr 1
  have hid : ∀ i c', get i = some c' → c'.id = i := fun i c' h => ((hget i c').1 h).2
  refine sorted_candidates (fun a => spos a.id) hspos ?_ (fun c' => Q c'.id && ov c') ?_
  · refine List.Pairwise.filterMap (R := fun a b : ChangeId => (a == b) = false) get
      (fun a b hab x hx y hy => ?_) ?_
    · intro e; subst e
      have h1 := hid a x hx; have h2 := hid b x hy
      rw [← h1, h2] at hab; simp at hab
    · exact Std.HashSet.distinct_toList.sublist List.filter_sublist
  · intro a
    simp only [List.mem_filterMap, List.mem_filter, mem_ids, List.mem_flatMap, Bool.and_eq_true, ov]
    constructor
    · rintro ⟨i, ⟨⟨p, hp, hi⟩, hq⟩, hg⟩
      obtain ⟨haS, rfl⟩ := (hget _ a).1 hg
      obtain ⟨c', hc', he, hw⟩ := (hix p a.id).1 hi
      refine ⟨haS, hq, ?_⟩
      have := (hget a.id c').2 ⟨hc', he⟩
      rw [hg] at this; cases this
      simp only [decide_eq_true_eq]
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, by simpa using hw⟩)
    · rintro ⟨haS, hq, hr⟩
      simp only [decide_eq_true_eq] at hr
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hr
      obtain ⟨hp, hw⟩ := List.mem_filter.1 hp
      exact ⟨a.id, ⟨⟨p, hp, (hix p a.id).2 ⟨a, haS, rfl, by simpa using hw⟩⟩, hq⟩,
        (hget a.id a).2 ⟨haS, rfl⟩⟩

/-- `staleByF` is the store filtered by "landed, not `c`, not in `c`'s past",
then the witnesses. -/
theorem staleByF_filter (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleByF S M c = (S.filter fun c' => decide (c'.id ∈ M) && decide (c'.id ≠ c.id) &&
      !reachB (depPairs S) c.id c'.id).filterMap (witness c) := by
  unfold staleByF
  rw [List.filterMap_filter, List.filterMap_filter]
  apply filterMap_congr'
  intro x _
  by_cases hm : x.id ∈ M
  · by_cases hne : x.id ≠ c.id
    · by_cases hr : reachB (depPairs S) c.id x.id = false
      · simp only [hm, hne, hr, decide_true, Bool.true_and, Bool.not_false,
          ↓reduceIte, witness, ne_eq, not_false_eq_true, and_true]
      · have hr' : reachB (depPairs S) c.id x.id = true := by simpa using hr
        simp [hm, hne, hr']
    · simp [hm, hne]
  · simp [hm]

/-! ## The narrow that needs no cut on `main` -/

/-- The stale witnesses of `c` from the read keys' writers, with ancestors
rejected by reachability over `es` rather than by a position on `main`. -/
def staleIxG (get : ChangeId → Option (Change R)) (ix : Path → List ChangeId)
    (es : List (ChangeId × ChangeId)) (fuel : Nat) (M : List ChangeId)
    (spos : ChangeId → Nat) (c : Change R) : List (ChangeId × List Path) :=
  let q := sidePast (adjOf es) fuel c.id
  let main := Std.HashSet.ofList M
  staleByG get ix (fun i => main.contains i && !decide (i = c.id) && !sideHas es q i) spos c

/-- **The index narrow is the scanning fallback's answer**, for any store and
any `main`: no `Based` hypothesis, so no causal cut. -/
theorem staleIxG_eq {S : List (Change R)} {M : List ChangeId} {c : Change R}
    {get : ChangeId → Option (Change R)} {ix : Path → List ChangeId}
    {es : List (ChangeId × ChangeId)} {fuel : Nat} {spos : ChangeId → Nat}
    (hget : ∀ i c', get i = some c' ↔ c' ∈ S ∧ c'.id = i)
    (hix : ∀ p i, i ∈ ix p ↔ ∃ c' ∈ S, c'.id = i ∧ p ∈ c'.writes)
    (hes : es = depPairs S)
    (hspos : S.Pairwise (fun a b => spos a.id < spos b.id)) :
    staleIxG get ix es fuel M spos c = staleByF S M c := by
  rw [staleByF_filter]
  unfold staleIxG
  dsimp only
  rw [staleByG_eq _ hget hix hspos]
  have hQ : (fun c' : Change R => (Std.HashSet.ofList M).contains c'.id &&
        !decide (c'.id = c.id) && !sideHas es (sidePast (adjOf es) fuel c.id) c'.id)
      = (fun c' : Change R => decide (c'.id ∈ M) && decide (c'.id ≠ c.id) &&
          !reachB (depPairs S) c.id c'.id) := by
    funext c'
    have hm : (Std.HashSet.ofList M).contains c'.id = decide (c'.id ∈ M) := by
      rw [Std.HashSet.contains_ofList]
      exact Bool.eq_iff_iff.2 (by simp)
    have hr : sideHas es (sidePast (adjOf es) fuel c.id) c'.id
        = reachB (depPairs S) c.id c'.id := by
      rw [sideHas_eq, reachA_eq, hes]
    rw [hm, hr]
    simp only [ne_eq, decide_not]
  rw [hQ]

end Mochi.Impl.Agent
