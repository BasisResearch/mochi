import Mochi.Lines.Graggle

/-!
# C13: deciding reachability in a finite graph

`reachB es a b` decides `TransGen` of the edge list `es` (a path of one or
more edges from `a` to `b`) by closing the set of vertices one edge away from
`a` under the edges, at most `|es| + 1` rounds. `reachB_iff` proves it exact
for every edge list: each round that adds a vertex lowers the number of edges
whose target is outside the set, so the set is closed within the fuel.

Used by `Agent/Clean.lean` to decide `Clean` of an arbitrary set-defined
graggle (the fallback when the fast flatten's serial run does not rank it).
-/

namespace Mochi.Impl.Agent

variable {α : Type} [DecidableEq α]

/-- Paths of one or more edges. -/
inductive Path' (es : List (α × α)) : α → α → Prop
  | edge {a b} : (a, b) ∈ es → Path' es a b
  | trans {a b c} : Path' es a b → Path' es b c → Path' es a c

/-- Targets of edges leaving the set whose target is outside it. -/
def grow (es : List (α × α)) (S : List α) : List α :=
  es.filterMap fun e => if S.contains e.1 && !S.contains e.2 then some e.2 else none

def close (es : List (α × α)) : Nat → List α → List α
  | 0, S => S
  | n + 1, S => if (grow es S).isEmpty then S else close es n (S ++ grow es S)

def reachSet (es : List (α × α)) (a : α) : List α :=
  close es (es.length + 1) (es.filterMap fun e => if e.1 = a then some e.2 else none)

def reachB (es : List (α × α)) (a b : α) : Bool := (reachSet es a).contains b

/-! ## Proofs -/

theorem mem_grow {es : List (α × α)} {S : List α} {x : α} :
    x ∈ grow es S ↔ ∃ e ∈ es, e.1 ∈ S ∧ e.2 ∉ S ∧ e.2 = x := by
  unfold grow
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    by_cases hc : (S.contains e.1 && !S.contains e.2) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
      refine ⟨e, he, hc.1, ?_, Option.some.inj h⟩
      intro hm; have := List.contains_iff_mem.2 hm; simp_all
    · rw [if_neg hc] at h; cases h
  · rintro ⟨e, he, h1, h2, rfl⟩
    refine ⟨e, he, ?_⟩
    rw [if_pos]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
    refine ⟨h1, ?_⟩
    cases h : S.contains e.2
    · rfl
    · exact absurd (List.contains_iff_mem.1 h) h2

/-- Edges whose target is outside `S`. -/
def outside (es : List (α × α)) (S : List α) : Nat := (es.filter fun e => !S.contains e.2).length

theorem filter_len_lt {β : Type} {p q : β → Bool} :
    ∀ {l : List β}, (∀ x ∈ l, p x = true → q x = true) → (∃ x ∈ l, q x = true ∧ p x = false) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | y :: l, hpq, ⟨x, hx, hqx, hpx⟩ => by
    have hle : ∀ (l : List β), (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
      intro l h
      induction l with
      | nil => simp
      | cons z l ih =>
        have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        cases hp : p z <;> cases hq : q z <;> simp [List.filter_cons, hp, hq] <;>
          first | omega | (have := h z (List.mem_cons_self ..) hp; simp_all)
    have hl : ∀ x ∈ l, p x = true → q x = true := fun x hx => hpq x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.1 hx with rfl | hx
    · have := hle l hl
      simp [List.filter_cons, hqx, hpx]; omega
    · have := filter_len_lt hl ⟨x, hx, hqx, hpx⟩
      cases hp : p y <;> cases hq : q y <;> simp [List.filter_cons, hp, hq] <;>
        first | omega | (have := hpq y (List.mem_cons_self ..) hp; simp_all)

theorem outside_lt {es : List (α × α)} {S : List α} (h : (grow es S).isEmpty = false) :
    outside es (S ++ grow es S) < outside es S := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ grow es S := by
    cases hg : grow es S with
    | nil => rw [hg] at h; cases h
    | cons x _ => exact ⟨x, List.mem_cons_self ..⟩
  obtain ⟨e, he, h1, h2, rfl⟩ := mem_grow.1 hx
  unfold outside
  apply filter_len_lt
  · intro y _ h'
    simp only [Bool.not_eq_true'] at h' ⊢
    apply Bool.eq_false_iff.2
    intro hm
    have hm := List.contains_iff_mem.1 hm
    have : (S ++ grow es S).contains y.2 = true := List.contains_iff_mem.2 (List.mem_append_left _ hm)
    rw [h'] at this; cases this
  · refine ⟨e, he, ?_, ?_⟩
    · simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 fun hm => h2 (List.contains_iff_mem.1 hm)
    · simp only [Bool.not_eq_false', List.contains_iff_mem, List.mem_append]
      exact .inr hx

theorem sub_close (es : List (α × α)) : ∀ (n : Nat) (S : List α), ∀ x ∈ S, x ∈ close es n S
  | 0, _, _, h => h
  | n + 1, S, x, h => by
    unfold close
    split
    · exact h
    · exact sub_close es n _ x (List.mem_append_left _ h)

theorem close_closed (es : List (α × α)) :
    ∀ (n : Nat) (S : List α), outside es S < n → ∀ e ∈ es, e.1 ∈ close es n S → e.2 ∈ close es n S
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, S, h, e, he, h1 => by
    unfold close at h1 ⊢
    split
    · next hg =>
      rw [if_pos hg] at h1
      apply Classical.byContradiction
      intro h2
      have := mem_grow.2 ⟨e, he, h1, h2, rfl⟩
      rw [List.isEmpty_iff.1 hg] at this
      exact absurd this List.not_mem_nil
    · next hg =>
      rw [if_neg hg] at h1
      exact close_closed es n _ (by have := outside_lt (Bool.eq_false_iff.2 hg); omega) e he h1

theorem close_sound (es : List (α × α)) (P : α → Prop)
    (hstep : ∀ e ∈ es, P e.1 → P e.2) : ∀ (n : Nat) (S : List α), (∀ x ∈ S, P x) → ∀ x ∈ close es n S, P x
  | 0, _, h => h
  | n + 1, S, h => by
    unfold close
    split
    · exact h
    · apply close_sound es P hstep n
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h x hx
      · obtain ⟨e, he, h1, -, rfl⟩ := mem_grow.1 hx
        exact hstep e he (h _ h1)

theorem outside_le (es : List (α × α)) (S : List α) : outside es S ≤ es.length :=
  List.length_filter_le _ _

/-- `reachB` decides paths. -/
theorem reachB_iff (es : List (α × α)) (a b : α) : reachB es a b = true ↔ Path' es a b := by
  unfold reachB reachSet
  rw [List.contains_iff_mem]
  constructor
  · intro h
    refine close_sound es (Path' es a) (fun e he hp => .trans hp (.edge he)) _ _ ?_ b h
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_filterMap.1 hx
    by_cases hea : e.1 = a
    · rw [if_pos hea] at hx
      cases hx
      exact .edge (hea ▸ he)
    · rw [if_neg hea] at hx; cases hx
  · intro h
    have hcl := close_closed es (es.length + 1)
      (es.filterMap fun e => if e.1 = a then some e.2 else none)
      (Nat.lt_succ_of_le (outside_le _ _))
    have key : ∀ x y, Path' es x y →
        (x = a ∨ x ∈ close es (es.length + 1) (es.filterMap fun e => if e.1 = a then some e.2 else none)) →
        y ∈ close es (es.length + 1) (es.filterMap fun e => if e.1 = a then some e.2 else none) := by
      intro x y hp
      induction hp with
      | @edge x y he =>
        rintro (rfl | hx)
        · exact sub_close es _ _ _ (List.mem_filterMap.2 ⟨(x, y), he, by simp⟩)
        · exact hcl (x, y) he hx
      | trans _ _ ih1 ih2 => exact fun hx => ih2 (.inr (ih1 hx))
    exact key a b h (.inl rfl)

end Mochi.Impl.Agent
