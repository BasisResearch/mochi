import Mochi.Fields.Three
import Mochi.Fields.Main

/-!
# The document of a three-way field merge, in closed form

`docOf (hist3 b h n)` (the document `mochi land` computes for a typed path,
`Fields/Three.lean`) is, at every key, the head's value where the head changed
it from the base, and the workspace's value otherwise (`docOf_hist3`). This is
the oracle of `tools/fields_resolve_check.lean`, now proved.

Corollary `docOf_hist3_same`: when both sides denote the same document, the
merge is that document, whatever the base. This is what lets a client resolve
identical bumps from the conflict's sides alone (C15c-D2 (A)).
-/

namespace Mochi.Fields

namespace Merge3

theorem dOf_none {fs : Fs} {k : Key} (hk : ∀ e ∈ fs, e.1 ≠ k) : dOf fs k = none := by
  unfold dOf
  induction fs with
  | nil => rfl
  | cons e fs ih =>
    obtain ⟨k', v⟩ := e
    have hne : k' ≠ k := hk _ (List.mem_cons_self ..)
    have : (k == k') = false := by simp [Ne.symm hne]
    simp [List.lookup, this, ih (fun e he => hk e (List.mem_cons_of_mem _ he))]

/-- A side changed a key exactly when its value there differs from the base's. -/
theorem mem_diffKeys_iff {b s : Fs} {k : Key} : k ∈ diffKeys b s ↔ dOf s k ≠ dOf b k := by
  rw [mem_diffKeys]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    unfold keys3
    rw [mem_keyList]
    exact Classical.byContradiction fun hn => h (by
      rw [dOf_none fun e he hek => hn ⟨e, by simp [he], hek⟩,
        dOf_none fun e he hek => hn ⟨e, by simp [he], hek⟩])

theorem key_of_dOf {fs : Fs} {k : Key} {v : Val} (h : dOf fs k = some v) : k ∈ keyList fs := by
  rw [mem_keyList]
  exact Classical.byContradiction fun hn => by
    rw [dOf_none fun e he hek => hn ⟨e, he, hek⟩] at h
    cases h

/-- The head of a filter is a member that passes it. -/
theorem head_filter {α} {p : α → Bool} {l : List α} {o : α} {r : List α}
    (h : l.filter p = o :: r) : o ∈ l ∧ p o = true := by
  have : o ∈ l.filter p := by rw [h]; exact List.mem_cons_self ..
  exact List.mem_filter.1 this

theorem docOf_of_head {ops B C : List Op} {k : Key} (hops : liveAt ops k = B ++ C)
    {v : Option Val} (hne : B ≠ []) (hv : ∀ o ∈ B, o.val = v) : docOf ops k = v := by
  unfold docOf
  rw [hops]
  cases B with
  | nil => exact absurd rfl hne
  | cons o r => exact hv o (List.mem_cons_self ..)

theorem docOf_of_nil {ops : List Op} {k : Key} (hops : liveAt ops k = []) : docOf ops k = none := by
  unfold docOf; rw [hops]

section
variable (b h n : Fs)

def lb : Nat := (keyList b).length
def lh : Nat := (diffKeys b h).length

theorem mem_hist3 {o : Op} : o ∈ hist3 b h n ↔
    o ∈ baseOps b ∨ o ∈ sideOps (lb b) b h ∨ o ∈ sideOps (lb b + lh b h) b n := by
  unfold hist3 lb lh; simp [List.mem_append]

/-- The ops each part writes at a key carry that part's value there. -/
theorem base_val {o : Op} (ho : o ∈ baseOps b) : o.val = dOf b o.key ∧ o.past = [] ∧ o.id < lb b := by
  have := mem_setOps ho
  exact ⟨this.2.1, this.2.2.1, by simpa [lb] using setOps_lt ho⟩

theorem side_val {start : Nat} {s : Fs} {o : Op} (ho : o ∈ sideOps start b s) :
    o.key ∈ diffKeys b s ∧ o.val = dOf s o.key ∧ o.past = basePast b ∧ start ≤ o.id := mem_setOps ho

/-- Side ops are never overwritten: nobody saw them. -/
theorem side_live {start : Nat} {s : Fs} (hs : lb b ≤ start) {o : Op} (ho : o ∈ sideOps start b s) :
    overwrittenB (hist3 b h n) o = false := by
  unfold overwrittenB
  rw [List.any_eq_false]
  intro q hq hqo
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hqo
  have hid := (side_val b ho).2.2.2
  rcases (mem_hist3 b h n).1 hq with hq | hq | hq
  · rw [(base_val b hq).2.1] at hqo; exact List.not_mem_nil hqo.2
  · rw [(side_val b hq).2.2.1] at hqo
    have := List.mem_range.1 hqo.2; unfold lb at hs; unfold basePast at this; omega
  · rw [(side_val b hq).2.2.1] at hqo
    have := List.mem_range.1 hqo.2; unfold lb at hs; unfold basePast at this; omega

/-- A base op is overwritten exactly when some side changed its key. -/
theorem base_over {o : Op} (ho : o ∈ baseOps b) (hc : o.key ∈ diffKeys b h ∨ o.key ∈ diffKeys b n) :
    overwrittenB (hist3 b h n) o = true := by
  unfold overwrittenB
  rw [List.any_eq_true]
  have hlt := (base_val b ho).2.2
  rcases hc with hc | hc
  · obtain ⟨q, hq, hk⟩ := setOps_mem_of_key (start := lb b) (past := basePast b) (s := h) hc
    refine ⟨q, (mem_hist3 b h n).2 (.inr (.inl hq)), ?_⟩
    rw [(side_val b hq).2.2.1]
    simp [hk, basePast, List.mem_range, lb] at hlt ⊢; exact hlt
  · obtain ⟨q, hq, hk⟩ := setOps_mem_of_key (start := lb b + lh b h) (past := basePast b) (s := n) hc
    refine ⟨q, (mem_hist3 b h n).2 (.inr (.inr hq)), ?_⟩
    rw [(side_val b hq).2.2.1]
    simp [hk, basePast, List.mem_range, lb] at hlt ⊢; exact hlt

theorem base_live {o : Op} (_ho : o ∈ baseOps b) (hc : o.key ∉ diffKeys b h ∧ o.key ∉ diffKeys b n) :
    overwrittenB (hist3 b h n) o = false := by
  unfold overwrittenB
  rw [List.any_eq_false]
  intro q hq hqo
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hqo
  rcases (mem_hist3 b h n).1 hq with hq | hq | hq
  · rw [(base_val b hq).2.1] at hqo; exact List.not_mem_nil hqo.2
  · exact hc.1 (hqo.1 ▸ (side_val b hq).1)
  · exact hc.2 (hqo.1 ▸ (side_val b hq).1)

/-- `liveAt` splits along the three parts. -/
theorem liveAt_hist3 (k : Key) : liveAt (hist3 b h n) k =
    (baseOps b).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) ++
    (sideOps (lb b) b h).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) ++
    (sideOps (lb b + lh b h) b n).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) := by
  unfold liveAt
  show (baseOps b ++ sideOps (lb b) b h ++ sideOps (lb b + lh b h) b n).filter
    (fun o => o.key == k && !overwrittenB (hist3 b h n) o) = _
  rw [List.filter_append, List.filter_append]

theorem filter_nil_of {l : List Op} {p : Op → Bool} (h : ∀ o ∈ l, p o = false) : l.filter p = [] :=
  List.filter_eq_nil_iff.2 fun o ho hp => by rw [h o ho] at hp; cases hp

/-- **The closed form.** -/
theorem docOf_hist3 (k : Key) :
    docOf (hist3 b h n) k = if dOf h k ≠ dOf b k then dOf h k else dOf n k := by
  have hsplit := liveAt_hist3 b h n k
  -- a side's filter at `k`: empty if it did not change `k`, else nonempty with its value
  have side_none : ∀ start (s : Fs), k ∉ diffKeys b s →
      (sideOps start b s).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) = [] := by
    intro start s hk
    apply filter_nil_of
    intro o ho
    have := (side_val b ho).1
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    exact .inl fun he => hk (he ▸ this)
  have side_some : ∀ start (s : Fs), lb b ≤ start → k ∈ diffKeys b s →
      (sideOps start b s).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) ≠ [] ∧
      ∀ o ∈ (sideOps start b s).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o),
        o.val = dOf s k := by
    intro start s hs hk
    refine ⟨?_, ?_⟩
    · obtain ⟨o, ho, hok⟩ := setOps_mem_of_key (start := start) (past := basePast b) (s := s) hk
      intro hnil
      have : o ∈ (sideOps start b s).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) :=
        List.mem_filter.2 ⟨ho, by simp [hok, side_live b h n hs ho]⟩
      rw [hnil] at this; exact List.not_mem_nil this
    · intro o ho
      obtain ⟨ho, hp⟩ := List.mem_filter.1 ho
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      rw [(side_val b ho).2.1, hp.1]
  have base_none : (k ∈ diffKeys b h ∨ k ∈ diffKeys b n) →
      (baseOps b).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) = [] := by
    intro hc
    apply filter_nil_of
    intro o ho
    by_cases hk : o.key = k
    · simp [base_over b h n ho (hk ▸ hc)]
    · simp [hk]
  by_cases hh : dOf h k ≠ dOf b k
  · simp only [hh, ne_eq, not_false_eq_true, ↓reduceIte]
    have hk := mem_diffKeys_iff.2 hh
    obtain ⟨hne, hv⟩ := side_some (lb b) h (Nat.le_refl _) hk
    exact docOf_of_head (by rw [hsplit, base_none (.inl hk), List.nil_append]) hne hv
  · simp only [hh, ↓reduceIte]
    have hkh : k ∉ diffKeys b h := fun hk => hh (mem_diffKeys_iff.1 hk)
    rw [side_none (lb b) h hkh, List.append_nil] at hsplit
    by_cases hn : dOf n k ≠ dOf b k
    · have hk := mem_diffKeys_iff.2 hn
      obtain ⟨hne, hv⟩ := side_some (lb b + lh b h) n (Nat.le_add_right _ _) hk
      exact docOf_of_head (C := []) (by rw [hsplit, base_none (.inr hk), List.nil_append, List.append_nil])
        hne hv
    · have hkn : k ∉ diffKeys b n := fun hk => hn (mem_diffKeys_iff.1 hk)
      have hbn : dOf n k = dOf b k := by simpa using hn
      rw [side_none _ n hkn, List.append_nil] at hsplit
      rw [hbn]
      cases hbk : dOf b k with
      | none =>
        apply docOf_of_nil
        rw [hsplit]
        apply filter_nil_of
        intro o ho
        by_cases hok : o.key = k
        · have := (base_val b ho).1; rw [hok, hbk] at this
          -- a base op has a value (`baseOps` sets keys of `b`)
          have hkb : k ∈ keyList b := hok ▸ (mem_setOps ho).1
          obtain ⟨e, he, hek⟩ := mem_keyList.1 hkb
          have hkb' : k ∈ keyList b := mem_keyList.2 ⟨e, he, hek⟩
          exact absurd hbk (fun hn => by
            obtain ⟨e', he', hek'⟩ := mem_keyList.1 hkb'
            obtain ⟨k', v'⟩ := e'
            simp only at hek'; subst hek'
            unfold dOf at hn
            rw [List.lookup_eq_none_iff] at hn
            exact absurd (hn _ he') (by simp))
        · simp [hok]
      | some v =>
        have hkb := key_of_dOf hbk
        obtain ⟨o, ho, hok⟩ := setOps_mem_of_key (start := 0) (past := []) (s := b) hkb
        refine docOf_of_head (C := []) (by rw [hsplit, List.append_nil]) ?_ ?_
        · intro hnil
          have : o ∈ (baseOps b).filter (fun o => o.key == k && !overwrittenB (hist3 b h n) o) :=
            List.mem_filter.2 ⟨ho, by simp [hok, base_live b h n ho ⟨hok ▸ hkh, hok ▸ hkn⟩]⟩
          rw [hnil] at this; exact List.not_mem_nil this
        · intro q hq
          obtain ⟨hq, hp⟩ := List.mem_filter.1 hq
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          rw [(base_val b hq).1, hp.1, hbk]

/-- **Identical sides.** When both sides denote the same document, the merge is
that document, whatever the base. -/
theorem docOf_hist3_same (hs : dOf h = dOf n) : docOf (hist3 b h n) = dOf h := by
  funext k
  rw [docOf_hist3]
  split
  · rfl
  · rw [hs]

end

end Merge3

end Mochi.Fields
