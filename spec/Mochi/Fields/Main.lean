import Mochi.Fields.Lemmas

/-!
# Fields: the main theorems (F1–F9 of `docs/proof-plan-fields.md`)

The headline, the field analogue of `Lines.graggle_iff_spec`:

> `fields_iff_spec`: on every well-formed history, the view denotes `d` **iff**
> every hb-respecting serial explanation of the ops runs to `d`.

So a field conflict is exactly nondeterminism at that key, and nothing else is
a conflict. Around it:

* order independence (`render_perm`, F1) and conservation (`conserve`, F2),
  with the non-vacuous form of conservation in `clean_applies`: on a clean
  view every op's assignment *is* the value of its field, unless a writer of
  that field that saw it replaced it;
* locality (`live_local`, `value_local`, `conflict_local`, F5–F6): a field's
  value and whether it conflicts depend only on the ops at that field, so a
  conflict belongs to one field and the rest of the file still has values;
* `disjoint_clean` (F7): two changes over disjoint fields merge cleanly, to
  both documents at once;
* `sequential_clean` (F9): a history where each op saw all earlier ones is
  clean and gives the sequential result, so the kind is not the trivial
  everything-conflicts one;
* the executable forms (`live_iff`, `conflict_iff`, `clean_iff`,
  `docOf_denotes`), which is what an implementation computes.

Brute-force evidence: `tools/fields_check.py`.
-/

namespace Mochi.Fields

/-! ## F1, F2: order independence and conservation -/

/-- F1 (T2): the view depends only on which ops there are, so the landing
order is irrelevant. -/
theorem render_perm {l₁ l₂ : List Op} (h : ∀ o, o ∈ l₁ ↔ o ∈ l₂) : render l₁ = render l₂ :=
  funext fun o => propext (h o)

/-- F2 (T4): every op is visible in the view. -/
theorem conserve (ops : List Op) (o : Op) (ho : o ∈ ops) : (render ops).Reflected o := by
  by_cases h : (render ops).Overwritten o
  · obtain ⟨q, hq, hqk, hqp⟩ := h
    exact .inr ⟨q, ⟨hq, hqk⟩, hqp⟩
  · exact .inl ⟨⟨ho, rfl⟩, h⟩

/-! ## The view determines a key's value -/

/-- With no conflict at `k`, all live writers of `k` agree. -/
theorem live_agree {ops : List Op} {k : Key} (hc : ¬ (render ops).Conflict k)
    {o₁ o₂ : Op} (h₁ : (render ops).live k o₁) (h₂ : (render ops).live k o₂) :
    o₁.val = o₂.val :=
  Classical.byContradiction fun h => hc ⟨o₁, o₂, h₁, h₂, h⟩

/-- A live writer's value is the denoted value of its field. -/
theorem live_val_eq {ops : List Op} {d : Doc} (hd : (render ops).Denotes d)
    {k : Key} {o : Op} (hl : (render ops).live k o) : d k = o.val := by
  cases ho : o.val with
  | some v => exact (hd.2 k v).2 ⟨o, hl, ho⟩
  | none =>
    cases hdk : d k with
    | none => rfl
    | some v =>
      obtain ⟨o2, hl2, hv2⟩ := (hd.2 k v).1 hdk
      rw [live_agree (hd.1 k) hl hl2, hv2] at ho
      simp at ho

/-- F4: a clean view denotes one document. -/
theorem denotes_unique {g : View} {d₁ d₂ : Doc}
    (h₁ : g.Denotes d₁) (h₂ : g.Denotes d₂) : d₁ = d₂ := by
  funext k
  cases hk₁ : d₁ k with
  | some v => rw [(h₂.2 k v).2 ((h₁.2 k v).1 hk₁)]
  | none =>
    cases hk₂ : d₂ k with
    | none => rfl
    | some v =>
      have hv := (h₁.2 k v).2 ((h₂.2 k v).1 hk₂)
      rw [hk₁] at hv
      simp at hv

/-- On a view that denotes `d`, every schedule gives every key `d`'s value. -/
theorem run_eq_denote {ops l : List Op} (hh : Hist ops) (hp : l.Perm ops)
    (hr : respects l = true) {d : Doc} (hd : (render ops).Denotes d) (k : Key) :
    run l emptyDoc k = d k := by
  rcases exists_last l k with ⟨o, hlast⟩ | hnone
  · rw [run_last hlast, live_val_eq hd (last_live hh hp hr hlast)]
  · rw [run_of_none hnone]
    cases hdk : d k with
    | none => rfl
    | some v =>
      obtain ⟨o, ⟨⟨ho, hok⟩, -⟩, -⟩ := (hd.2 k v).1 hdk
      exact absurd hok (hnone o (hp.mem_iff.2 ho))


/-! ## F3: the view is exactly the serial specification -/

/-- **F3**: on a well-formed history, the view denotes `d` iff every serial
explanation of the ops yields `d`. The field analogue of
`Lines.graggle_iff_spec`. -/
theorem fields_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    (render ops).Denotes d ↔ SpecDenotes ops d := by
  constructor
  · intro hd
    refine ⟨⟨ops, List.Perm.refl _, h.respects, ?_⟩, ?_⟩
    · exact funext (run_eq_denote h (List.Perm.refl _) h.respects hd)
    · rintro d' ⟨l, hp, hr, rfl⟩
      exact funext (run_eq_denote h hp hr hd)
  · rintro ⟨⟨l, hp, hr, hrun⟩, huniq⟩
    constructor
    · -- no field conflicts: two disagreeing live writers give two documents
      rintro k ⟨o₁, o₂, hl₁, hl₂, hne⟩
      obtain ⟨l₁, hp₁, hr₁, hlast₁⟩ := live_last h hl₁
      obtain ⟨l₂, hp₂, hr₂, hlast₂⟩ := live_last h hl₂
      have he₁ : run l₁ emptyDoc = d := huniq _ ⟨l₁, hp₁, hr₁, rfl⟩
      have he₂ : run l₂ emptyDoc = d := huniq _ ⟨l₂, hp₂, hr₂, rfl⟩
      apply hne
      rw [← run_last hlast₁ emptyDoc, ← run_last hlast₂ emptyDoc, he₁, he₂]
    · intro k v
      constructor
      · intro hdk
        rw [← hrun] at hdk
        rcases exists_last l k with ⟨o, hlast⟩ | hnone
        · exact ⟨o, last_live h hp hr hlast, by rw [← run_last hlast emptyDoc]; exact hdk⟩
        · rw [run_of_none hnone] at hdk
          simp [emptyDoc] at hdk
      · rintro ⟨o, hl, hv⟩
        obtain ⟨l', hp', hr', hlast'⟩ := live_last h hl
        have := huniq _ ⟨l', hp', hr', rfl⟩
        rw [← this, run_last hlast', hv]

/-- F2, the content: on a clean view every op's assignment is the value of its
field, unless a writer of that field that saw it replaced it. No edit is
silently lost. -/
theorem clean_applies {ops : List Op} {d : Doc} (hd : (render ops).Denotes d)
    {o : Op} (ho : o ∈ ops) :
    d o.key = o.val ∨ ∃ q ∈ ops, q.key = o.key ∧ o.id ∈ q.past := by
  by_cases hw : (render ops).Overwritten o
  · obtain ⟨q, hq, hqk, hqp⟩ := hw
    exact .inr ⟨q, hq, hqk, hqp⟩
  · exact .inl (live_val_eq hd ⟨⟨ho, rfl⟩, hw⟩)

/-! ## F5, F6: a field is local

A field's value and whether it conflicts are functions of the ops at that
field. That is what "conflicts on that field only" means: the conflicted
fields do not take the rest of the file with them. -/

theorem live_local {ops : List Op} {k : Key} {o : Op} :
    (render ops).live k o ↔ (render (ops.filter (fun p => p.key == k))).live k o := by
  constructor
  · rintro ⟨⟨ho, hok⟩, hw⟩
    refine ⟨⟨List.mem_filter.2 ⟨ho, by simp [hok]⟩, hok⟩, ?_⟩
    rintro ⟨q, hq, hqk, hqp⟩
    exact hw ⟨q, (List.mem_filter.1 hq).1, hqk, hqp⟩
  · rintro ⟨⟨ho, hok⟩, hw⟩
    refine ⟨⟨(List.mem_filter.1 ho).1, hok⟩, ?_⟩
    rintro ⟨q, hq, hqk, hqp⟩
    refine hw ⟨q, List.mem_filter.2 ⟨hq, ?_⟩, hqk, hqp⟩
    simp [hqk.trans hok]

theorem value_local {ops : List Op} {k : Key} {v : Val} :
    (render ops).value k v ↔ (render (ops.filter (fun p => p.key == k))).value k v := by
  constructor
  · rintro ⟨o, hl, hv⟩; exact ⟨o, live_local.1 hl, hv⟩
  · rintro ⟨o, hl, hv⟩; exact ⟨o, live_local.2 hl, hv⟩

theorem conflict_local {ops : List Op} {k : Key} :
    (render ops).Conflict k ↔ (render (ops.filter (fun p => p.key == k))).Conflict k := by
  constructor
  · rintro ⟨a, b, ha, hb, hne⟩; exact ⟨a, b, live_local.1 ha, live_local.1 hb, hne⟩
  · rintro ⟨a, b, ha, hb, hne⟩; exact ⟨a, b, live_local.2 ha, live_local.2 hb, hne⟩

/-- Dropping whole fields leaves every remaining field's value and conflict
status alone. With `P` "this field does not conflict", the rest of the file is
a clean view with the same values. -/
theorem filter_filter_key (ops : List Op) (P : Key → Bool) {k : Key} (hk : P k = true) :
    (ops.filter (fun p => P p.key)).filter (fun p => p.key == k) =
      ops.filter (fun p => p.key == k) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  cases h : p.key == k with
  | false => simp
  | true =>
    have hpk : p.key = k := by simpa using h
    simp [hpk, hk]

theorem value_restrict {ops : List Op} {P : Key → Bool} {k : Key} {v : Val} (hk : P k = true) :
    (render (ops.filter (fun p => P p.key))).value k v ↔ (render ops).value k v := by
  rw [value_local, filter_filter_key ops P hk, ← value_local]

theorem conflict_restrict {ops : List Op} {P : Key → Bool} {k : Key} (hk : P k = true) :
    (render (ops.filter (fun p => P p.key))).Conflict k ↔ (render ops).Conflict k := by
  rw [conflict_local, filter_filter_key ops P hk, ← conflict_local]

/-- A key no op writes has no value. -/
theorem value_of_not_writer {ops : List Op} {k : Key} {v : Val}
    (h : ∀ o ∈ ops, o.key ≠ k) : ¬ (render ops).value k v := by
  rintro ⟨o, ⟨⟨ho, hok⟩, -⟩, -⟩
  exact h o ho hok

/-! ## F7: disjoint fields merge cleanly -/

/-- **F7**: two changes whose fields are disjoint merge cleanly, and the result
is both documents at once. Two agents bumping different dependencies never
conflict. -/
theorem disjoint_clean {ops₁ ops₂ : List Op} {d₁ d₂ : Doc}
    (hk : ∀ o₁ ∈ ops₁, ∀ o₂ ∈ ops₂, o₁.key ≠ o₂.key)
    (h₁ : (render ops₁).Denotes d₁) (h₂ : (render ops₂).Denotes d₂) :
    (render (ops₁ ++ ops₂)).Denotes (fun k => (d₁ k).or (d₂ k)) := by
  -- at every key, one of the two sides has no op
  have side : ∀ k : Key, ((∀ o ∈ ops₂, o.key ≠ k) ∧
      (ops₁ ++ ops₂).filter (fun p => p.key == k) = ops₁.filter (fun p => p.key == k)) ∨
      ((∀ o ∈ ops₁, o.key ≠ k) ∧
      (ops₁ ++ ops₂).filter (fun p => p.key == k) = ops₂.filter (fun p => p.key == k)) := by
    intro k
    by_cases h : ∀ o ∈ ops₂, o.key ≠ k
    · refine .inl ⟨h, ?_⟩
      have : ops₂.filter (fun p => p.key == k) = [] := by
        apply List.filter_eq_nil_iff.2
        intro p hp
        simpa using h p hp
      rw [List.filter_append, this, List.append_nil]
    · refine .inr ⟨?_, ?_⟩
      · obtain ⟨o₂, ho₂, he⟩ := by
          simpa using h
        intro o₁ ho₁
        rw [← he]
        exact hk o₁ ho₁ o₂ ho₂
      · have : ops₁.filter (fun p => p.key == k) = [] := by
          apply List.filter_eq_nil_iff.2
          intro p hp
          obtain ⟨o₂, ho₂, he⟩ := by simpa using h
          simpa [he] using hk p hp o₂ ho₂
        rw [List.filter_append, this, List.nil_append]
  constructor
  · intro k hc
    rw [conflict_local] at hc
    rcases side k with ⟨-, he⟩ | ⟨-, he⟩
    · rw [he, ← conflict_local] at hc; exact h₁.1 k hc
    · rw [he, ← conflict_local] at hc; exact h₂.1 k hc
  · intro k v
    rcases side k with ⟨hno, he⟩ | ⟨hno, he⟩
    · have hd₂ : d₂ k = none := by
        cases hk₂ : d₂ k with
        | none => rfl
        | some w => exact absurd ((h₂.2 k w).1 hk₂) (value_of_not_writer hno)
      show (d₁ k).or (d₂ k) = some v ↔ (render (ops₁ ++ ops₂)).value k v
      rw [hd₂, value_local, he, ← value_local, ← h₁.2 k v]
      simp
    · have hd₁ : d₁ k = none := by
        cases hk₁ : d₁ k with
        | none => rfl
        | some w => exact absurd ((h₁.2 k w).1 hk₁) (value_of_not_writer hno)
      show (d₁ k).or (d₂ k) = some v ↔ (render (ops₁ ++ ops₂)).value k v
      rw [hd₁, value_local, he, ← value_local, ← h₂.2 k v]
      simp

/-! ## Executable forms -/

theorem overwrittenB_iff {ops : List Op} {o : Op} :
    overwrittenB ops o = true ↔ (render ops).Overwritten o := by
  unfold overwrittenB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨q, hq, by simpa using h.1, by simpa using h.2⟩
  · rintro ⟨q, hq, hqk, hqp⟩
    exact ⟨q, hq, by simp [hqk, hqp]⟩

theorem live_iff {ops : List Op} {k : Key} {o : Op} :
    o ∈ liveAt ops k ↔ (render ops).live k o := by
  unfold liveAt
  rw [List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨ho, hk, hw⟩
    refine ⟨⟨ho, by simpa using hk⟩, ?_⟩
    rw [← overwrittenB_iff]
    simpa using hw
  · rintro ⟨⟨ho, hk⟩, hw⟩
    refine ⟨ho, by simp [hk], ?_⟩
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.2 fun h => hw (overwrittenB_iff.1 h)

theorem conflict_iff {ops : List Op} {k : Key} :
    conflictAtB ops k = true ↔ (render ops).Conflict k := by
  unfold conflictAtB
  cases hl : liveAt ops k with
  | nil =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨a, b, ha, -, -⟩
    have := live_iff.2 ha
    rw [hl] at this
    exact absurd this List.not_mem_nil
  | cons o l =>
    have hmem : ∀ x, x ∈ o :: l → (render ops).live k x := by
      intro x hx; exact live_iff.1 (by rw [hl]; exact hx)
    rw [List.any_eq_true]
    constructor
    · rintro ⟨q, hq, hne⟩
      exact ⟨q, o, hmem q (List.mem_cons_of_mem _ hq), hmem o (List.mem_cons_self ..),
        by simpa using hne⟩
    · rintro ⟨a, b, ha, hb, hne⟩
      have hal : a ∈ o :: l := by rw [← hl]; exact live_iff.2 ha
      have hbl : b ∈ o :: l := by rw [← hl]; exact live_iff.2 hb
      by_cases hao : a.val = o.val
      · have hbo : b.val ≠ o.val := fun e => hne (hao.trans e.symm)
        refine ⟨b, ?_, by simp [hbo]⟩
        rcases List.mem_cons.1 hbl with hbx | hbl
        · exact absurd (by rw [hbx]) hbo
        · exact hbl
      · refine ⟨a, ?_, by simp [hao]⟩
        rcases List.mem_cons.1 hal with hax | hal
        · exact absurd (by rw [hax]) hao
        · exact hal

theorem mem_keysOf {ops : List Op} {k : Key} : k ∈ keysOf ops ↔ ∃ o ∈ ops, o.key = k := by
  unfold keysOf
  rw [List.mem_eraseDups, List.mem_map]

/-- The keys `mochi land` reports are exactly the conflicted fields. -/
theorem mem_conflictKeys {ops : List Op} {k : Key} :
    k ∈ conflictKeys ops ↔ (render ops).Conflict k := by
  unfold conflictKeys
  rw [List.mem_filter, conflict_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨a, -, ⟨⟨ha, hak⟩, -⟩, -, -⟩ := h
    exact mem_keysOf.2 ⟨a, ha, hak⟩

/-- F3 for the executable form: the view is clean exactly when no field
conflicts, and then `docOf` is the document. -/
theorem clean_iff {ops : List Op} : cleanB ops = true ↔ ∀ k, ¬ (render ops).Conflict k := by
  unfold cleanB
  constructor
  · intro h k hc
    have : k ∈ conflictKeys ops := mem_conflictKeys.2 hc
    rw [beq_iff_eq] at h
    rw [h] at this
    exact absurd this List.not_mem_nil
  · intro h
    rw [beq_iff_eq]
    apply List.eq_nil_iff_forall_not_mem.2
    intro k hk
    exact h k (mem_conflictKeys.1 hk)

theorem docOf_denotes {ops : List Op} (h : ∀ k, ¬ (render ops).Conflict k) :
    (render ops).Denotes (docOf ops) := by
  refine ⟨h, fun k v => ?_⟩
  unfold docOf
  cases hl : liveAt ops k with
  | nil =>
    show (none : Option Val) = some v ↔ _
    constructor
    · intro he; simp at he
    · rintro ⟨o, hlive, -⟩
      have hm := live_iff.2 hlive
      rw [hl] at hm
      exact absurd hm List.not_mem_nil
  | cons o l =>
    have ho : (render ops).live k o := live_iff.1 (by rw [hl]; exact List.mem_cons_self ..)
    show o.val = some v ↔ _
    constructor
    · intro he; exact ⟨o, ho, he⟩
    · rintro ⟨o2, ho2, hv2⟩
      rw [live_agree (h k) ho ho2, hv2]

theorem clean_iff_no_conflict {ops : List Op} :
    (render ops).Clean ↔ ∀ k, ¬ (render ops).Conflict k := by
  constructor
  · rintro ⟨d, hd⟩; exact hd.1
  · intro h; exact ⟨docOf ops, docOf_denotes h⟩

/-- The spec, in executable form: on a well-formed history the computed
document is the one every serial explanation gives. -/
theorem docOf_spec {ops : List Op} (h : Hist ops) (hc : cleanB ops = true) :
    SpecDenotes ops (docOf ops) :=
  (fields_iff_spec h _).1 (docOf_denotes (clean_iff.1 hc))

/-! ## F9: not the trivial kind -/

theorem pairwise_total {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _ => by simp
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with hax | hal
    · rcases List.mem_cons.1 hb with hbx | hbl
      · exact absurd (hax.trans hbx.symm) hab
      · exact .inl (by rw [hax]; exact h.1 b hbl)
    · rcases List.mem_cons.1 hb with hbx | hbl
      · exact .inr (by rw [hbx]; exact h.1 a hal)
      · exact pairwise_total h.2 a hal b hbl hab

/-- **F9**: a history where every op saw all the earlier ones is clean and
denotes the sequential result. So the kind is not the trivial
everything-conflicts one, and a single agent's edits never conflict with
themselves. -/
theorem sequential_clean {ops : List Op} (h : Hist ops)
    (hseq : ops.Pairwise (fun a b => a.id ∈ b.past)) :
    (render ops).Denotes (run ops emptyDoc) := by
  have hnc : ∀ k, ¬ (render ops).Conflict k := by
    rintro k ⟨a, b, ⟨⟨ha, hak⟩, hwa⟩, ⟨⟨hb, hbk⟩, hwb⟩, hne⟩
    have hab : a ≠ b := fun e => hne (e ▸ rfl)
    rcases pairwise_total hseq a ha b hb hab with hs | hs
    · exact hwa ⟨b, hb, hbk.trans hak.symm, hs⟩
    · exact hwb ⟨a, ha, hak.trans hbk.symm, hs⟩
  have hd := docOf_denotes hnc
  have he : run ops emptyDoc = docOf ops :=
    funext (run_eq_denote h (List.Perm.refl _) h.respects hd)
  rw [he]
  exact hd

end Mochi.Fields
