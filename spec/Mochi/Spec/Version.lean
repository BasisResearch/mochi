import Mochi.Spec.Landing
import Mochi.Store.Snapshot

/-!
# C27: landing by key versions on a linear `main`

The hot state keeps, per key, the position on `main` of the last landing that
wrote it (`Repo.version`). A workspace on `main@n` has seen exactly the
landings at positions `< n` (`Based`). Then a landing is stale exactly when a
key it read moved after its base (`stale_iff_version`), and at a key no
landing wrote after its base, the content after landing is the base's plus the
change's own (`content_unmoved`), so conflicts are decided per key from the
base and the change, except at the keys that moved (`conflicted_iff_version`).
New statements only: `Stale`, `Conflicted` and `FlagsOK` are unchanged.
-/

namespace Mochi

variable {R : Registry}

/-- The landed changes a workspace on `main@n` sees: positions `< n`. -/
def Repo.baseAt (r : Repo R) (n : Nat) : List (Change R) :=
  r.store.filter fun c => c.id ∈ r.main.take n

/-- The landing at position `i` of `main` wrote `p`. -/
def Repo.writesAt (r : Repo R) (i : Nat) (p : Path) : Bool :=
  r.store.any fun c => (some c.id == r.main[i]?) && decide (p ∈ c.writes)

/-- The key version: the position on `main` of the last landing that wrote `p`. -/
def Repo.version (r : Repo R) (p : Path) : Option Nat :=
  (List.range r.main.length).reverse.find? (r.writesAt · p)

/-- `p` moved after `main@n`: its version is `n` or later. -/
def Repo.Moved (r : Repo R) (n : Nat) (p : Path) : Prop :=
  (r.version p).any (n ≤ ·) = true

instance (r : Repo R) (n : Nat) (p : Path) : Decidable (r.Moved n p) :=
  inferInstanceAs (Decidable (_ = true))

/-- `c` is based on `main@n`: of the landed changes, it saw exactly those at
positions `< n`. -/
def Based (r : Repo R) (c : Change R) (n : Nat) : Prop :=
  n ≤ r.main.length ∧ ∀ c' ∈ r.landed, (InPast r.store c.id c'.id ↔ c'.id ∈ r.main.take n)

namespace Version

theorem nodup_map_inj {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (he ▸ List.mem_map_of_mem hb') h.1
    · subst hb'; exact absurd (he.symm ▸ List.mem_map_of_mem ha') h.1
    · exact nodup_map_inj h.2 ha' hb' he

theorem eq_of_id {S : List (Change R)} (hw : WF S) {a b : Change R} (ha : a ∈ S) (hb : b ∈ S)
    (h : a.id = b.id) : a = b :=
  nodup_map_inj hw.ids_unique ha hb h

theorem nodup_idx {α} : ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
    l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, h, i, j, hi, hj, he => by
    rw [List.nodup_cons] at h
    cases i with
    | zero => cases j with
      | zero => rfl
      | succ j => exact absurd (List.mem_iff_getElem.2 ⟨j, Nat.lt_of_succ_lt_succ hj, he.symm⟩) h.1
    | succ i => cases j with
      | zero => exact absurd (List.mem_iff_getElem.2 ⟨i, Nat.lt_of_succ_lt_succ hi, he⟩) h.1
      | succ j => exact congrArg (· + 1) (nodup_idx h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) he)

theorem getElem_mem_take {α} {l : List α} {i n : Nat} (hi : i < l.length) (h : i < n) : l[i] ∈ l.take n :=
  List.mem_iff_getElem.2 ⟨i, by simp [List.length_take]; omega, List.getElem_take⟩

theorem not_mem_take {α} {l : List α} (hl : l.Nodup) {i n : Nat} (hi : i < l.length) (h : n ≤ i) :
    l[i] ∉ l.take n := by
  intro hm
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hm
  rw [List.getElem_take] at he
  have := nodup_idx hl (by simp [List.length_take] at hj; omega) hi he
  simp [List.length_take] at hj; omega

/-- The search behind `version`: the largest `i < m` with `f i`. -/
theorem find_rev_ge (f : Nat → Bool) : ∀ (m : Nat) {i : Nat}, i < m → f i = true →
    ∃ v, (List.range m).reverse.find? f = some v ∧ i ≤ v
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hi, hf => by
    rw [List.range_succ, List.reverse_append]
    by_cases hm : f m = true
    · exact ⟨m, by simp [hm], by omega⟩
    · have him : i < m := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact h
        · subst h; exact absurd hf hm
      obtain ⟨v, hv, hle⟩ := find_rev_ge f m him hf
      exact ⟨v, by simp [hm, hv], hle⟩

theorem find_rev_some {f : Nat → Bool} {m v : Nat} (h : (List.range m).reverse.find? f = some v) :
    v < m ∧ f v = true :=
  ⟨List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some h)), List.find?_some h⟩

theorem mem_opsAt {S : List (Change R)} {p : Path} {o : (R.kindOf p).Op} :
    o ∈ opsAt S p ↔ ∃ d ∈ S, o ∈ d.opsAt p := by
  simp [opsAt, List.mem_flatMap]

/-- A landed writer of an unmoved key sits in the base. -/
theorem unmoved_base {r : Repo R} {n : Nat} {p : Path} (hp : ¬ r.Moved n p) {d : Change R}
    (hd : d ∈ r.store) (hdm : d.id ∈ r.main) (hw : p ∈ d.writes) : d.id ∈ r.main.take n := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hdm
  have hwa : r.writesAt i p = true := by
    simp only [Repo.writesAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨d, hd, by rw [List.getElem?_eq_getElem hi, he], hw⟩
  obtain ⟨v, hv, hle⟩ := find_rev_ge (r.writesAt · p) r.main.length hi hwa
  have hvn : v < n := by
    by_cases h : n ≤ v
    · exact absurd (by simp [Repo.Moved, Repo.version, hv, h]) hp
    · omega
  rw [← he]; exact getElem_mem_take hi (by omega)

end Version

open Version

/-- **Staleness is the version check.** -/
theorem stale_iff_version {r : Repo R} {c : Change R} {n : Nat}
    (hm : r.main.Nodup) (hc : c.id ∉ r.main) (hb : Based r c n) :
    Stale r c ↔ ∃ p ∈ c.reads, r.Moved n p := by
  obtain ⟨hn, hb⟩ := hb
  constructor
  · rintro ⟨c', hl, hnp, -, p, hr, hw'⟩
    refine ⟨p, hr, ?_⟩
    have hcs : c' ∈ r.store := (List.mem_filter.1 hl).1
    have hcm : c'.id ∈ r.main := by simpa using (List.mem_filter.1 hl).2
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hcm
    have hin : n ≤ i := by
      by_cases h : i < n
      · exact absurd ((hb c' hl).2 (he ▸ getElem_mem_take hi h)) hnp
      · omega
    have hwa : r.writesAt i p = true := by
      simp only [Repo.writesAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨c', hcs, by rw [List.getElem?_eq_getElem hi, he], hw'⟩
    obtain ⟨v, hv, hle⟩ := find_rev_ge (r.writesAt · p) r.main.length hi hwa
    simp only [Repo.Moved, Repo.version, hv, Option.any_some, decide_eq_true_eq]
    omega
  · rintro ⟨p, hr, hmv⟩
    simp only [Repo.Moved, Repo.version] at hmv
    cases hv : (List.range r.main.length).reverse.find? (r.writesAt · p) with
    | none => rw [hv] at hmv; cases hmv
    | some v =>
      rw [hv] at hmv
      have hnv : n ≤ v := by simpa using hmv
      obtain ⟨hvl, hwa⟩ := find_rev_some hv
      simp only [Repo.writesAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwa
      obtain ⟨d, hd, hid, hpw⟩ := hwa
      rw [List.getElem?_eq_getElem hvl, Option.some.injEq] at hid
      have hdm : d.id ∈ r.main := hid ▸ List.getElem_mem hvl
      have hl : d ∈ r.landed := List.mem_filter.2 ⟨hd, by simpa using hdm⟩
      refine ⟨d, hl, fun hip => ?_, fun he => hc (he ▸ hdm), p, hr, hpw⟩
      exact not_mem_take hm hvl hnv (hid ▸ (hb d hl).1 hip)

/-- At a key that did not move after `main@n`, the content after landing `c`
is the view of the base and `c`. -/
theorem content_unmoved {r : Repo R} {c : Change R} {n : Nat} (hw : WF r.store)
    (hc : c ∈ r.store) {p : Path} (hp : ¬ r.Moved n p) :
    ({ r with main := r.main ++ [c.id] } : Repo R).content p = view (r.baseAt n ++ [c]) p := by
  apply view_congr_ops
  intro o
  simp only [Repo.landed, mem_opsAt, List.mem_filter, Repo.baseAt, List.mem_append, List.mem_singleton,
    decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨hd, hdm⟩, ho⟩
    rcases hdm with hdm | hdm
    · exact ⟨d, .inl ⟨hd, unmoved_base hp hd hdm (Change.writes_of_opsAt ho)⟩, ho⟩
    · exact ⟨d, .inr (eq_of_id hw hd hc hdm), ho⟩
  · rintro ⟨d, hd, ho⟩
    rcases hd with ⟨hd, hdt⟩ | rfl
    · exact ⟨d, ⟨hd, .inl (List.mem_of_mem_take hdt)⟩, ho⟩
    · exact ⟨d, ⟨hc, .inr rfl⟩, ho⟩

/-- **Conflicts by version.** A landing is conflicted exactly when a key it
writes is not clean after: at a key that moved, the content after landing;
at one that did not, the view of the base and `c` alone. -/
theorem conflicted_iff_version {r : Repo R} {c : Change R} {n : Nat} (hw : WF r.store)
    (hc : c ∈ r.store) :
    Conflicted r c ↔ ∃ p ∈ c.writes, ¬ (R.kindOf p).Clean
      (if r.Moved n p then ({ r with main := r.main ++ [c.id] } : Repo R).content p
       else view (r.baseAt n ++ [c]) p) := by
  unfold Conflicted
  constructor
  · rintro ⟨p, hp, hn'⟩
    refine ⟨p, hp, ?_⟩
    split
    · exact hn'
    · next hmv => rw [← content_unmoved hw hc hmv]; exact hn'
  · rintro ⟨p, hp, hn'⟩
    refine ⟨p, hp, ?_⟩
    split at hn'
    · exact hn'
    · next hmv => rw [content_unmoved hw hc hmv]; exact hn'

/-- An unmoved key is read from the hot state: the base's view is the current content. -/
theorem content_base_unmoved {r : Repo R} {n : Nat}
    {p : Path} (hp : ¬ r.Moved n p) :
    view (r.baseAt n) p = r.content p := by
  apply view_congr_ops
  intro o
  simp only [Repo.landed, mem_opsAt, List.mem_filter, Repo.baseAt, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨hd, hdt⟩, ho⟩
    exact ⟨d, ⟨hd, List.mem_of_mem_take hdt⟩, ho⟩
  · rintro ⟨d, ⟨hd, hdm⟩, ho⟩
    exact ⟨d, ⟨hd, unmoved_base hp hd hdm (Change.writes_of_opsAt ho)⟩, ho⟩

/-- The landed ops on `p` at positions `n` or later. -/
def Repo.opsSince (r : Repo R) (n : Nat) (p : Path) : List (R.kindOf p).Op :=
  opsAt (r.store.filter fun c => c.id ∈ r.main.drop n) p

/-- **Any key, from the hot state.** The content at `p` after landing `c` is the
current content at `p` joined with `c`'s ops on `p`. -/
theorem content_land (M : ∀ p, Merge (R.kindOf p)) {r : Repo R} {c : Change R}
    (hw : WF r.store) (hc : c ∈ r.store) (p : Path) :
    ({ r with main := r.main ++ [c.id] } : Repo R).content p =
      (M p).join (r.content p) ((R.kindOf p).render (c.opsAt p)) := by
  show (R.kindOf p).render _ = (M p).join ((R.kindOf p).render _) _
  rw [← (M p).render_append]
  apply (R.kindOf p).render_perm
  intro o
  simp only [Repo.landed, mem_opsAt, List.mem_append, List.mem_filter, List.mem_singleton,
    decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨hd, hdm | hdm⟩, ho⟩
    · exact .inl ⟨d, ⟨hd, hdm⟩, ho⟩
    · exact .inr (eq_of_id hw hd hc hdm ▸ ho)
  · rintro (⟨d, ⟨hd, hdm⟩, ho⟩ | ho)
    · exact ⟨d, ⟨hd, .inl hdm⟩, ho⟩
    · exact ⟨c, ⟨hc, .inr rfl⟩, ho⟩

/-- The same from the base: the base's view at `p`, the ops landed on `p` since
`main@n`, and `c`'s. -/
theorem content_land_since (M : ∀ p, Merge (R.kindOf p)) {r : Repo R} {c : Change R} {n : Nat}
    (hw : WF r.store) (hc : c ∈ r.store) (p : Path) :
    ({ r with main := r.main ++ [c.id] } : Repo R).content p =
      (M p).join (view (r.baseAt n) p)
        ((M p).join ((R.kindOf p).render (r.opsSince n p)) ((R.kindOf p).render (c.opsAt p))) := by
  show (R.kindOf p).render _ = (M p).join ((R.kindOf p).render _) _
  rw [← (M p).render_append, ← (M p).render_append]
  apply (R.kindOf p).render_perm
  intro o
  simp only [Repo.landed, Repo.baseAt, Repo.opsSince, mem_opsAt, List.mem_append, List.mem_filter,
    List.mem_singleton, decide_eq_true_eq]
  have hmain : ∀ x, x ∈ r.main ↔ x ∈ r.main.take n ∨ x ∈ r.main.drop n := fun x => by
    rw [← List.mem_append, List.take_append_drop]
  constructor
  · rintro ⟨d, ⟨hd, hdm | hdm⟩, ho⟩
    · rcases (hmain _).1 hdm with h | h
      · exact .inl ⟨d, ⟨hd, h⟩, ho⟩
      · exact .inr (.inl ⟨d, ⟨hd, h⟩, ho⟩)
    · exact .inr (.inr (eq_of_id hw hd hc hdm ▸ ho))
  · rintro (⟨d, ⟨hd, h⟩, ho⟩ | ⟨d, ⟨hd, h⟩, ho⟩ | ho)
    · exact ⟨d, ⟨hd, .inl ((hmain _).2 (.inl h))⟩, ho⟩
    · exact ⟨d, ⟨hd, .inl ((hmain _).2 (.inr h))⟩, ho⟩
    · exact ⟨c, ⟨hc, .inr rfl⟩, ho⟩

/-! ## Which workspaces are based (step 2)

A landing depends only on its workspace's base, so `main` is not linear in
general: a change sees the landings in its causal past, not every landing
before it. `Linear r k`: the change at position `k` saw exactly `main`'s first
`k + 1` entries. A change on a linear base is `Based` (`based_of_linear`), so is
one stacked on an unlanded change that is (`based_stacked`), and linearity
survives every later step (`linear_run`). -/

/-- The change at position `k` of `main` saw exactly the first `k + 1` entries. -/
def Linear (r : Repo R) (k : Nat) : Prop :=
  ∃ f, r.main[k]? = some f ∧ ∀ x ∈ r.main, (x = f ∨ InPast r.store f x) ↔ x ∈ r.main.take (k + 1)

/-- What every run keeps: ids unique, `main` without repeats and in the store,
and the dependencies of a landed change landed. -/
structure Repo.Inv (r : Repo R) : Prop where
  ids : (r.store.map (·.id)).Nodup
  main : r.main.Nodup
  mainIn : ∀ x ∈ r.main, ∃ c ∈ r.store, c.id = x
  depsIn : ∀ c ∈ r.store, c.id ∈ r.main → ∀ d ∈ c.deps, d ∈ r.main

namespace Version

theorem inPast_iff {S : List (Change R)} (hu : (S.map (·.id)).Nodup) {c : Change R} (hc : c ∈ S)
    {y : ChangeId} : InPast S c.id y ↔ y ∈ c.deps ∨ ∃ d ∈ c.deps, InPast S d y := by
  constructor
  · have key : ∀ x y, InPast S x y → ∀ c ∈ S, c.id = x → (y ∈ c.deps ∨ ∃ d ∈ c.deps, InPast S d y) := by
      intro x y h
      induction h with
      | dep hc' hd =>
        intro c hc he
        rw [nodup_map_inj hu hc hc' he]; exact .inl hd
      | trans _ h2 ih1 _ =>
        intro c hc he
        rcases ih1 c hc he with hb | ⟨e, he', hp⟩
        · exact .inr ⟨_, hb, h2⟩
        · exact .inr ⟨e, he', .trans hp h2⟩
    exact fun h => key _ _ h c hc rfl
  · rintro (h | ⟨d, hd, hp⟩)
    · exact .dep hc h
    · exact .trans (.dep hc hd) hp

theorem inPast_mono {S S' : List (Change R)} (hS : ∀ c ∈ S, c ∈ S') {a b : ChangeId}
    (h : InPast S a b) : InPast S' a b := by
  induction h with
  | dep hc hd => exact .dep (hS _ hc) hd
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The past of a landed change, in a larger store, is its past in `r`, and landed. -/
theorem past_back {r : Repo R} (hi : r.Inv) {S' : List (Change R)}
    (hS : ∀ c ∈ S', c.id ∈ r.main → c ∈ r.store) {a b : ChangeId} (h : InPast S' a b) :
    a ∈ r.main → InPast r.store a b ∧ b ∈ r.main := by
  induction h with
  | dep hc hd =>
    intro ha
    have hc' := hS _ hc ha
    exact ⟨.dep hc' hd, hi.depsIn _ hc' ha _ hd⟩
  | trans _ _ ih1 ih2 =>
    intro ha
    obtain ⟨h1, hb⟩ := ih1 ha
    obtain ⟨h2, hd⟩ := ih2 hb
    exact ⟨.trans h1 h2, hd⟩

end Version

theorem based_of_linear {r : Repo R} {c : Change R} {f : ChangeId} {k : Nat}
    (hw : WF r.store) (hc : c ∈ r.store) (hk : r.main[k]? = some f) (hd : c.deps = [f])
    (hl : Linear r k) : Based r c (k + 1) := by
  obtain ⟨f', hk', hl⟩ := hl
  rw [hk] at hk'; cases hk'
  obtain ⟨hkl, -⟩ := List.getElem?_eq_some_iff.1 hk
  refine ⟨hkl, fun c' hc' => ?_⟩
  rw [inPast_iff hw.ids_unique hc, hd]
  have hm : c'.id ∈ r.main := by simpa using (List.mem_filter.1 hc').2
  rw [← hl _ hm]
  simp

/-- `based_of_linear` needing only unique ids. -/
theorem based_of_linear' {r : Repo R} {c : Change R} {f : ChangeId} {k : Nat}
    (hu : (r.store.map (·.id)).Nodup) (hc : c ∈ r.store) (hk : r.main[k]? = some f) (hd : c.deps = [f])
    (hl : Linear r k) : Based r c (k + 1) := by
  obtain ⟨f', hk', hl⟩ := hl
  rw [hk] at hk'; cases hk'
  obtain ⟨hkl, -⟩ := List.getElem?_eq_some_iff.1 hk
  refine ⟨hkl, fun c' hc' => ?_⟩
  rw [inPast_iff hu hc, hd]
  have hm : c'.id ∈ r.main := by simpa using (List.mem_filter.1 hc').2
  rw [← hl _ hm]
  simp

/-- Stacked workspaces: on an unlanded change that is based on `main@n`. -/
theorem based_stacked {r : Repo R} {c a : Change R} {n : Nat} (hw : WF r.store) (hc : c ∈ r.store)
    (hd : c.deps = [a.id]) (hu : a.id ∉ r.main) (hb : Based r a n) : Based r c n := by
  refine ⟨hb.1, fun c' hc' => ?_⟩
  rw [inPast_iff hw.ids_unique hc, hd, ← hb.2 c' hc']
  have hm : c'.id ∈ r.main := by simpa using (List.mem_filter.1 hc').2
  have hne : c'.id ≠ a.id := fun h => hu (h ▸ hm)
  simp [hne]

theorem main_nodup_run {g : Gate R} {r r' : Repo R} (h : Run g r r') (hm : r.main.Nodup) :
    r'.main.Nodup := by
  induction h with
  | refl => exact hm
  | step st _ ih =>
    apply ih
    cases st with
    | submit => exact hm
    | land c _ hn =>
      exact List.nodup_append.2 ⟨hm, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact fun h => hn (h ▸ ha)⟩

theorem inv_step {g : Gate R} {r r' : Repo R} (st : Step g r r') (hi : r.Inv) : r'.Inv := by
  cases st with
  | submit c fresh =>
    refine ⟨?_, hi.main, fun x hx => ?_, fun c' hc' hm d hd => ?_⟩
    · rw [List.map_append, List.nodup_append]
      exact ⟨hi.ids, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun a ha b hb => by simp at hb; rw [hb]; exact fun h => fresh (h ▸ ha)⟩
    · obtain ⟨c', hc', he⟩ := hi.mainIn x hx; exact ⟨c', List.mem_append_left _ hc', he⟩
    · rcases List.mem_append.1 hc' with hc' | hc'
      · exact hi.depsIn c' hc' hm d hd
      · rw [List.mem_singleton.1 hc'] at hm
        obtain ⟨c'', hc'', he⟩ := hi.mainIn _ hm
        exact absurd (he ▸ List.mem_map_of_mem hc'') fresh
  | land c hc hn deps _ =>
    refine ⟨hi.ids, ?_, fun x hx => ?_, fun c' hc' hm d hd => ?_⟩
    · exact List.nodup_append.2 ⟨hi.main, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact fun h => hn (h ▸ ha)⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hi.mainIn x hx
      · exact ⟨c, hc, (List.mem_singleton.1 hx).symm⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ (hi.depsIn c' hc' hm d hd)
      · have := nodup_map_inj hi.ids hc' hc (List.mem_singleton.1 hm)
        subst this; exact List.mem_append_left _ (deps d hd)

theorem inv_run {g : Gate R} {r r' : Repo R} (h : Run g r r') (hi : r.Inv) : r'.Inv := by
  induction h with
  | refl => exact hi
  | step st _ ih => exact ih (inv_step st hi)

theorem linear_step {g : Gate R} {r r' : Repo R} (st : Step g r r') (hi : r.Inv) {k : Nat}
    (hl : Linear r k) : Linear r' k := by
  obtain ⟨f, hk, hl⟩ := hl
  obtain ⟨hkl, hkf⟩ := List.getElem?_eq_some_iff.1 hk
  have hf : f ∈ r.main := hkf ▸ List.getElem_mem hkl
  cases st with
  | submit c fresh =>
    refine ⟨f, hk, fun x hx => ?_⟩
    rw [← hl x hx]
    constructor
    · rintro (h | h)
      · exact .inl h
      · refine .inr (past_back hi (fun c' hc' hm => ?_) h hf).1
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact hc'
        · rw [List.mem_singleton.1 hc'] at hm
          obtain ⟨c'', hc'', he⟩ := hi.mainIn _ hm
          exact absurd (he ▸ List.mem_map_of_mem hc'') fresh
    · rintro (h | h)
      · exact .inl h
      · exact .inr (inPast_mono (fun c' hc' => List.mem_append_left _ hc') h)
  | land c hc hn _ _ =>
    refine ⟨f, by rw [List.getElem?_append_left hkl]; exact hk, fun x hx => ?_⟩
    show (x = f ∨ InPast r.store f x) ↔ x ∈ (r.main ++ [c.id]).take (k + 1)
    rw [List.take_append_of_le_length hkl]
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · rw [List.mem_singleton.1 hx]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ hf) hn
        · exact absurd (past_back hi (fun c' hc' _ => hc') h hf).2 hn
      · intro h; exact absurd (List.mem_of_mem_take h) hn

theorem linear_run {g : Gate R} {r r' : Repo R} (h : Run g r r') (hi : r.Inv) {k : Nat}
    (hl : Linear r k) : Linear r' k := by
  induction h with
  | refl => exact hl
  | step st _ ih => exact ih (inv_step st hi) (linear_step st hi hl)

/-! ## Heads are linear

`Repo.frontier`: the landed changes no landed change depends on (the heads).
Every landing is in a head's past (`covered`), so with one head the last
landing is linear (`linear_frontier`), and a change on every head, landed, is
linear (`linear_mergeHeads`). These are the bases `workspace new --base head`
and `refresh` choose (`Agent/LinearHead.lean`, `linear_head`). -/

def Repo.frontier (r : Repo R) : List ChangeId :=
  r.main.filter fun i => !r.landed.any (·.deps.contains i)

/-- A landing's dependencies landed before it. -/
def Repo.Ordered (r : Repo R) : Prop :=
  ∀ c ∈ r.store, ∀ i (hi : i < r.main.length), r.main[i] = c.id → ∀ d ∈ c.deps, d ∈ r.main.take i

theorem mem_frontier {r : Repo R} {x : ChangeId} :
    x ∈ r.frontier ↔ x ∈ r.main ∧ ¬ ∃ c ∈ r.landed, x ∈ c.deps := by
  simp [Repo.frontier]

theorem ordered_step {g : Gate R} {r r' : Repo R} (st : Step g r r') (hi : r.Inv) (ho : r.Ordered) :
    r'.Ordered := by
  cases st with
  | submit c fresh =>
    intro c' hc' i hi' he d hd
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact ho c' hc' i hi' he d hd
    · rw [List.mem_singleton.1 hc'] at he
      obtain ⟨c'', hc'', he'⟩ := hi.mainIn _ (he ▸ List.getElem_mem hi')
      exact absurd (he' ▸ List.mem_map_of_mem hc'') fresh
  | land c hc hn deps _ =>
    intro c' hc' i hi' he d hd
    show d ∈ (r.main ++ [c.id]).take i
    simp only [List.length_append, List.length_singleton] at hi'
    by_cases hil : i < r.main.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hil)]
      have he' : r.main[i] = c'.id := by rw [← he]; exact (List.getElem_append_left hil).symm
      exact ho c' hc' i hil he' d hd
    · have hie : i = r.main.length := by omega
      subst hie
      have he' : c.id = c'.id := by rw [← he]; simp
      have := nodup_map_inj hi.ids hc hc' he'
      subst this
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact deps d hd

theorem ordered_run {g : Gate R} {r r' : Repo R} (h : Run g r r') (hi : r.Inv) (ho : r.Ordered) :
    r'.Ordered := by
  induction h with
  | refl => exact ho
  | step st _ ih => exact ih (inv_step st hi) (ordered_step st hi ho)

theorem inv_empty : (⟨[], []⟩ : Repo R).Inv :=
  ⟨List.nodup_nil, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem ordered_empty : (⟨[], []⟩ : Repo R).Ordered := fun _ h => absurd h List.not_mem_nil

/-- A dependency of a landing sits strictly before it on `main`. -/
theorem dep_before {r : Repo R} (hi : r.Inv) (ho : r.Ordered) {c : Change R} (hc : c ∈ r.store)
    {j : Nat} (hj : j < r.main.length) (he : r.main[j] = c.id) {i : Nat} (hi' : i < r.main.length)
    (hd : r.main[i] ∈ c.deps) : i < j := by
  obtain ⟨i', hi'', he'⟩ := List.mem_iff_getElem.1 (ho c hc j hj he _ hd)
  rw [List.getElem_take] at he'
  have := nodup_idx hi.main (by simp [List.length_take] at hi''; omega) hi' he'
  simp [List.length_take] at hi''; omega

/-- Every landing is a head or in a head's past. -/
theorem covered {r : Repo R} (hi : r.Inv) (ho : r.Ordered) {x : ChangeId} (hx : x ∈ r.main) :
    ∃ f ∈ r.frontier, x = f ∨ InPast r.store f x := by
  obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hx
  have key : ∀ m i (hi' : i < r.main.length), r.main.length - i ≤ m →
      ∃ f ∈ r.frontier, r.main[i] = f ∨ InPast r.store f r.main[i] := by
    intro m
    induction m with
    | zero => intro i hi' hm; omega
    | succ m ih =>
      intro i hi' hm
      by_cases hf : r.main[i] ∈ r.frontier
      · exact ⟨_, hf, .inl rfl⟩
      · have : ∃ c ∈ r.landed, r.main[i] ∈ c.deps :=
          Classical.byContradiction fun hn => hf (mem_frontier.2 ⟨List.getElem_mem hi', hn⟩)
        obtain ⟨c, hcl, hd⟩ := this
        obtain ⟨hcs, hcm⟩ := List.mem_filter.1 hcl
        have hcm : c.id ∈ r.main := by simpa using hcm
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hcm
        have hij := dep_before hi ho hcs hj hje hi' hd
        obtain ⟨f, hf', hor⟩ := ih j hj (by omega)
        refine ⟨f, hf', .inr ?_⟩
        have hdep : InPast r.store c.id r.main[i] := .dep hcs hd
        rw [hje] at hor
        rcases hor with h | h
        · rw [← h]; exact hdep
        · exact .trans h hdep
  exact key _ i hi' (Nat.le_refl _)

/-- One head: the last landing is linear. -/
theorem linear_frontier {r : Repo R} (hi : r.Inv) (ho : r.Ordered) {f : ChangeId}
    (hf : r.frontier = [f]) : Linear r (r.main.length - 1) := by
  have hfm : f ∈ r.main := (mem_frontier.1 (hf ▸ List.mem_singleton_self f)).1
  have hne : 0 < r.main.length := List.length_pos_of_mem hfm
  have hl : r.main.length - 1 < r.main.length := by omega
  have hlast : r.main[r.main.length - 1] ∈ r.frontier := by
    refine mem_frontier.2 ⟨List.getElem_mem hl, fun ⟨c, hcl, hd⟩ => ?_⟩
    obtain ⟨hcs, hcm⟩ := List.mem_filter.1 hcl
    have hcm : c.id ∈ r.main := by simpa using hcm
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hcm
    have := dep_before hi ho hcs hj hje hl hd
    omega
  rw [hf, List.mem_singleton] at hlast
  refine ⟨f, by rw [List.getElem?_eq_getElem hl, hlast], fun x hx => ?_⟩
  rw [Nat.sub_add_cancel hne, List.take_length]
  refine ⟨fun _ => hx, fun _ => ?_⟩
  obtain ⟨f', hf', hor⟩ := covered hi ho hx
  rw [hf, List.mem_singleton] at hf'
  exact hf' ▸ hor

/-- A change on every head, landed, is linear. -/
theorem linear_mergeHeads {r : Repo R} (hi : r.Inv) (ho : r.Ordered) {m : Change R}
    (hm : m ∈ r.store) (hd : m.deps = r.frontier) :
    Linear { r with main := r.main ++ [m.id] } r.main.length := by
  refine ⟨m.id, by simp, fun x hx => ?_⟩
  show (x = m.id ∨ InPast r.store m.id x) ↔ x ∈ (r.main ++ [m.id]).take (r.main.length + 1)
  have : (r.main ++ [m.id]).take (r.main.length + 1) = r.main ++ [m.id] := by
    rw [List.take_of_length_le]; simp
  rw [this]
  refine ⟨fun _ => hx, fun _ => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨f, hf, hor⟩ := covered hi ho hx
    have hdep : InPast r.store m.id f := .dep hm (hd ▸ hf)
    rcases hor with h | h
    · exact .inr (h ▸ hdep)
    · exact .inr (.trans hdep h)
  · exact .inl (List.mem_singleton.1 hx)

/-! ## The linearity bit, from a running frontier

`linear_iff_frontier`: position `k` is linear exactly when every head of
`main`'s first `k` entries is a dependency of the change at `k`. The heads
move by one step per landing (`frontier_upto_succ`), so the bit costs the
landing's dependencies. -/

/-- `main`'s first `k` entries, same store. -/
def Repo.upto (r : Repo R) (k : Nat) : Repo R := { r with main := r.main.take k }

namespace Version

/-- What a change at position `j` saw lies before `j`. -/
theorem past_take {r : Repo R} (ho : r.Ordered) {a b : ChangeId} (h : InPast r.store a b) :
    ∀ j (hj : j < r.main.length), r.main[j] = a → b ∈ r.main.take j := by
  induction h with
  | dep hc hd => intro j hj he; exact ho _ hc j hj he _ hd
  | trans _ _ ih1 ih2 =>
    intro j hj he
    obtain ⟨j', hj', he'⟩ := List.mem_take_iff_getElem.1 (ih1 j hj he)
    have hjl : j' < j := by omega
    exact List.take_subset_take_left _ (Nat.le_of_lt hjl)
      (ih2 j' (by omega) he')

theorem upto_inv {r : Repo R} (hi : r.Inv) (ho : r.Ordered) (k : Nat) : (r.upto k).Inv := by
  refine ⟨hi.ids, hi.main.sublist (List.take_sublist _ _), fun x hx => hi.mainIn x (List.mem_of_mem_take hx),
    fun c hc hm d hd => ?_⟩
  obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.1 hm
  have hjl : j < r.main.length := by omega
  exact List.take_subset_take_left _ (by omega) (ho c hc j hjl he d hd)

theorem upto_ordered {r : Repo R} (ho : r.Ordered) (k : Nat) : (r.upto k).Ordered := by
  intro c hc i hi he d hd
  have hik : i < k := by simp [Repo.upto] at hi; omega
  have hil : i < r.main.length := by simp [Repo.upto] at hi; omega
  have he' : r.main[i] = c.id := by rw [← he]; simp [Repo.upto, List.getElem_take]
  have := ho c hc i hil he' d hd
  simpa [Repo.upto, List.take_take, Nat.min_eq_left (Nat.le_of_lt hik)] using this

/-- The last step of a path in the past. -/
theorem inPast_last {S : List (Change R)} {a b : ChangeId} (h : InPast S a b) :
    ∃ e ∈ S, b ∈ e.deps ∧ (e.id = a ∨ InPast S a e.id) := by
  induction h with
  | dep hc hd => exact ⟨_, hc, hd, .inl rfl⟩
  | trans h1 _ _ ih2 =>
    obtain ⟨e, he, hd, hor⟩ := ih2
    rcases hor with h | h
    · exact ⟨e, he, hd, .inr (h ▸ h1)⟩
    · exact ⟨e, he, hd, .inr (.trans h1 h)⟩

end Version

theorem mem_upto_landed {r : Repo R} {k : Nat} {e : Change R} :
    e ∈ (r.upto k).landed ↔ e ∈ r.store ∧ e.id ∈ r.main.take k := by
  show e ∈ r.store.filter _ ↔ _
  rw [List.mem_filter]
  exact and_congr_right fun _ => ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- The heads after one more landing. -/
theorem frontier_upto_succ {r : Repo R} (hi : r.Inv) (ho : r.Ordered) {k : Nat} (hk : k < r.main.length)
    {c : Change R} (hc : c ∈ r.store) (he : r.main[k] = c.id) (x : ChangeId) :
    x ∈ (r.upto (k + 1)).frontier ↔ (x ∈ (r.upto k).frontier ∧ x ∉ c.deps) ∨ x = c.id := by
  have htake : r.main.take (k + 1) = r.main.take k ++ [c.id] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, he]; rfl
  have hland : ∀ e, e ∈ (r.upto (k + 1)).landed ↔ e ∈ (r.upto k).landed ∨ e = c := by
    intro e
    rw [mem_upto_landed, mem_upto_landed, htake, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨hs, h | h⟩
      · exact .inl ⟨hs, h⟩
      · exact .inr (nodup_map_inj hi.ids hs hc h)
    · rintro (⟨hs, h⟩ | rfl)
      · exact ⟨hs, .inl h⟩
      · exact ⟨hc, .inr rfl⟩
  have hck : c.id ∉ r.main.take k := by rw [← he]; exact not_mem_take hi.main hk (Nat.le_refl _)
  have hnotdep : ∀ e ∈ (r.upto k).landed, c.id ∉ e.deps := by
    intro e hel hd
    obtain ⟨hs, hm⟩ := mem_upto_landed.1 hel
    obtain ⟨j, hj, hje⟩ := List.mem_take_iff_getElem.1 hm
    have hjl : j < r.main.length := by omega
    have := ho e hs j hjl hje _ hd
    exact hck (List.take_subset_take_left _ (by omega) this)
  have hcself : c.id ∉ c.deps := fun hd => hck (ho c hc k hk he _ hd)
  simp only [mem_frontier]
  constructor
  · rintro ⟨hx, hn⟩
    show _ ∨ _
    have hx' : x ∈ r.main.take k ++ [c.id] := htake ▸ hx
    rcases List.mem_append.1 hx' with hx' | hx'
    · refine .inl ⟨⟨hx', fun ⟨e, hel, hd⟩ => hn ⟨e, (hland e).2 (.inl hel), hd⟩⟩,
        fun hd => hn ⟨c, (hland c).2 (.inr rfl), hd⟩⟩
    · exact .inr (List.mem_singleton.1 hx')
  · rintro (⟨⟨hx, hn⟩, hnd⟩ | rfl)
    · refine ⟨by show x ∈ r.main.take (k + 1); rw [htake]; exact List.mem_append_left _ hx,
        fun ⟨e, hel, hd⟩ => ?_⟩
      rcases (hland e).1 hel with hel | rfl
      · exact hn ⟨e, hel, hd⟩
      · exact hnd hd
    · refine ⟨by show c.id ∈ r.main.take (k + 1); rw [htake]; exact List.mem_append_right _ (List.mem_singleton_self _),
        fun ⟨e, hel, hd⟩ => ?_⟩
      rcases (hland e).1 hel with hel | rfl
      · exact hnotdep e hel hd
      · exact hcself hd

/-- **The linearity bit.** -/
theorem linear_iff_frontier {r : Repo R} (hi : r.Inv) (ho : r.Ordered) {k : Nat} (hk : k < r.main.length)
    {c : Change R} (hc : c ∈ r.store) (he : r.main[k] = c.id) :
    Linear r k ↔ ∀ h ∈ (r.upto k).frontier, h ∈ c.deps := by
  have hck : c.id ∉ r.main.take k := by rw [← he]; exact not_mem_take hi.main hk (Nat.le_refl _)
  have htake : r.main.take (k + 1) = r.main.take k ++ [c.id] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, he]; rfl
  constructor
  · rintro ⟨f, hf, hl⟩ h hh
    rw [List.getElem?_eq_getElem hk, he, Option.some.injEq] at hf
    subst hf
    obtain ⟨hhm, hhn⟩ := mem_frontier.1 hh
    have hhmain : h ∈ r.main := List.mem_of_mem_take hhm
    have := (hl h hhmain).2 (htake ▸ List.mem_append_left _ hhm)
    rcases this with rfl | hp
    · exact absurd hhm hck
    · rcases (inPast_iff hi.ids hc).1 hp with hd | ⟨d, hd, hp'⟩
      · exact hd
      · exfalso
        have hdk : d ∈ r.main.take k := ho c hc k hk he d hd
        obtain ⟨jd, hjd, hjde⟩ := List.mem_take_iff_getElem.1 hdk
        have hjdl : jd < r.main.length := by omega
        obtain ⟨e, hes, hhd, hor⟩ := inPast_last hp'
        have hek : e.id ∈ r.main.take k := by
          rcases hor with h' | h'
          · rw [h']; exact hdk
          · exact List.take_subset_take_left _ (by omega) (past_take ho h' jd hjdl hjde)
        exact hhn ⟨e, mem_upto_landed.2 ⟨hes, hek⟩, hhd⟩
  · intro hfr
    refine ⟨c.id, by rw [List.getElem?_eq_getElem hk, he], fun x hx => ?_⟩
    rw [htake, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | hp)
      · exact .inr rfl
      · exact .inl (past_take ho hp k hk he)
    · rintro (hx' | rfl)
      · obtain ⟨h, hh, hor⟩ := covered (upto_inv hi ho k) (upto_ordered ho k) hx'
        have hdep : InPast r.store c.id h := .dep hc (hfr h hh)
        rcases hor with rfl | hp
        · exact .inr hdep
        · exact .inr (.trans hdep hp)
      · exact .inl rfl

/-! ## Maps that keep ids and dependencies

Staleness, linearity and the base read only ids, dependencies and `main`, so
they hold of a store exactly when they hold of its image under a map that
keeps ids and dependencies (as dropping op pasts does, `Forge.Thin.thin`). -/

section MapIds

variable {f : Change R → Change R} (hid : ∀ c, (f c).id = c.id) (hdeps : ∀ c, (f c).deps = c.deps)
include hid hdeps

theorem inPast_map {S : List (Change R)} {a b : ChangeId} : InPast (S.map f) a b ↔ InPast S a b := by
  constructor
  · intro h
    induction h with
    | dep hc hd =>
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      rw [hid]; exact .dep hc0 (hdeps c0 ▸ hd)
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  · intro h
    induction h with
    | dep hc hd =>
      rename_i c d
      have := InPast.dep (S := S.map f) (List.mem_map_of_mem hc) (by rw [hdeps]; exact hd)
      rwa [hid] at this
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2

omit hdeps in
theorem landed_map {S : List (Change R)} {M : List ChangeId} :
    (⟨S.map f, M⟩ : Repo R).landed = (⟨S, M⟩ : Repo R).landed.map f := by
  simp [Repo.landed, List.filter_map, Function.comp_def, hid]

theorem based_map {S : List (Change R)} {M : List ChangeId} {c : Change R} {n : Nat} :
    Based (⟨S.map f, M⟩ : Repo R) (f c) n ↔ Based (⟨S, M⟩ : Repo R) c n := by
  unfold Based
  rw [landed_map hid]
  simp only [List.forall_mem_map, hid, inPast_map hid hdeps]

theorem inv_map {r : Repo R} (hi : r.Inv) : (⟨r.store.map f, r.main⟩ : Repo R).Inv := by
  refine ⟨?_, hi.main, fun x hx => ?_, fun c hc hm d hd => ?_⟩
  · simpa [List.map_map, Function.comp_def, hid] using hi.ids
  · obtain ⟨c, hc, he⟩ := hi.mainIn x hx; exact ⟨f c, List.mem_map_of_mem hc, by rw [hid, he]⟩
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    rw [hdeps] at hd; rw [hid] at hm
    exact hi.depsIn c0 hc0 hm d hd

theorem ordered_map {r : Repo R} (ho : r.Ordered) : (⟨r.store.map f, r.main⟩ : Repo R).Ordered := by
  intro c hc i hi he d hd
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  rw [hdeps] at hd; rw [hid] at he
  exact ho c0 hc0 i hi he d hd

end MapIds

end Mochi
