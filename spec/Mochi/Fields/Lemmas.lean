import Mochi.Fields.Basic

/-!
# Fields: the lemmas behind `fields_iff_spec`

Three groups:

* **Histories.** What well-formedness gives: no op saw itself, happens-before
  is asymmetric, and `past` is downward closed, so a transitive sighting is a
  direct one. The order a history was built in is itself a schedule
  (`Hist.respects`).
* **Running a schedule.** The value of a key after a schedule is the value its
  *last writer* assigned (`run_last`), or untouched if it has none
  (`run_of_none`). `exists_last` splits every list that way.
* **The bridge both ways.** `last_live`: the last writer of a key in any
  schedule is live in the view. `live_last`: every live writer of a key is the
  last writer of it in *some* schedule — the construction that makes a field
  conflict exactly nondeterminism at that key.
-/

namespace Mochi.Fields

theorem mem_snoc {α : Type} {l : List α} {x a : α} (h : a ∈ l ++ [x]) : a ∈ l ∨ a = x := by
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  · exact .inr (List.mem_singleton.1 h)

/-! ## Histories -/

/-- Every id in any op's past is the id of an op of the history. -/
theorem Hist.past_mem {ops : List Op} (h : Hist ops) :
    ∀ o ∈ ops, ∀ i ∈ o.past, i ∈ ops.map (·.id) := by
  induction h with
  | nil => intro o ho; exact absurd ho List.not_mem_nil
  | @snoc os n hh hfresh hpast _ ih =>
    intro p hp i hi
    rw [List.map_append]
    rcases mem_snoc hp with hp | hp
    · exact List.mem_append_left _ (ih p hp i hi)
    · exact List.mem_append_left _ (hpast i (hp ▸ hi))

/-- No op saw itself. -/
theorem Hist.not_self {ops : List Op} (h : Hist ops) : ∀ o ∈ ops, o.id ∉ o.past := by
  induction h with
  | nil => intro o ho; exact absurd ho List.not_mem_nil
  | @snoc os n hh hfresh hpast _ ih =>
    intro p hp hi
    rcases mem_snoc hp with hp | hp
    · exact ih p hp hi
    · subst hp
      exact hfresh (hpast p.id hi)

/-- Happens-before is asymmetric. -/
theorem Hist.asymm {ops : List Op} (h : Hist ops) :
    ∀ a ∈ ops, ∀ b ∈ ops, a.id ∈ b.past → b.id ∉ a.past := by
  induction h with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | @snoc os n hh hfresh hpast _ ih =>
    intro a ha b hbm hab hba
    rcases mem_snoc ha with ha' | ha' <;> rcases mem_snoc hbm with hb' | hb'
    · exact ih a ha' b hb' hab hba
    · exact hfresh (hb' ▸ Hist.past_mem hh a ha' _ hba)
    · exact hfresh (ha' ▸ Hist.past_mem hh b hb' _ hab)
    · rw [ha', hb'] at hab
      exact hfresh (hpast _ hab)

/-- `past` is downward closed: what an op's author saw, saw only what it saw. -/
theorem Hist.closed {ops : List Op} (h : Hist ops) :
    ∀ a ∈ ops, ∀ b ∈ ops, b.id ∈ a.past → ∀ i ∈ b.past, i ∈ a.past := by
  induction h with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | @snoc os n hh hfresh hpast hclosed ih =>
    intro a ha b hbm hba i hi
    rcases mem_snoc ha with ha' | ha'
    · rcases mem_snoc hbm with hb' | hb'
      · exact ih a ha' b hb' hba i hi
      · exact absurd (hb' ▸ Hist.past_mem hh a ha' _ hba) hfresh
    · rcases mem_snoc hbm with hb' | hb'
      · exact ha' ▸ hclosed b hb' (ha' ▸ hba) i hi
      · rw [ha', hb'] at hba
        exact absurd (hpast _ hba) hfresh

/-! ## Schedules -/

theorem respects_pairwise : ∀ {l : List Op},
    respects l = true → l.Pairwise (fun a b => ¬ hb b a)
  | [], _ => List.Pairwise.nil
  | o :: l, h => by
    rw [respects, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons (fun b hbm => ?_) (respects_pairwise h.2)
    have := h.1 b hbm
    simpa using this

theorem pairwise_respects : ∀ {l : List Op},
    l.Pairwise (fun a b => ¬ hb b a) → respects l = true
  | [], _ => rfl
  | o :: l, h => by
    rw [List.pairwise_cons] at h
    rw [respects, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun b hbm => ?_, pairwise_respects h.2⟩
    simpa using h.1 b hbm

/-- The order a history was built in is a schedule. -/
theorem Hist.respects {ops : List Op} (h : Hist ops) : respects ops = true := by
  apply pairwise_respects
  induction h with
  | nil => exact List.Pairwise.nil
  | @snoc os n hh hfresh hpast _ ih =>
    rw [List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hbm hba
    have hbn : b = n := List.mem_singleton.1 hbm
    have hmem : b.id ∈ a.past := by simpa [Mochi.Fields.hb] using hba
    exact hfresh (hbn ▸ Hist.past_mem hh a ha _ hmem)

/-! ## Running a schedule -/

theorem run_append (l₁ l₂ : List Op) (d : Doc) : run (l₁ ++ l₂) d = run l₂ (run l₁ d) := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons o l ih => simp only [List.cons_append, run, ih]

/-- A schedule with no writer of `k` leaves `k` alone. -/
theorem run_of_none : ∀ {l : List Op} {k : Key}, (∀ q ∈ l, q.key ≠ k) →
    ∀ d : Doc, run l d k = d k
  | [], _, _, _ => rfl
  | o :: l, k, h, d => by
    have hne : ¬ (k = o.key) := fun e => h o (List.mem_cons_self ..) e.symm
    rw [run, run_of_none (fun q hq => h q (List.mem_cons_of_mem _ hq)) (step o d)]
    simp [step, hne]

/-- `o` is the last writer of `k` in `l`. -/
def LastWriter (l : List Op) (k : Key) (o : Op) : Prop :=
  ∃ pre post, l = pre ++ o :: post ∧ o.key = k ∧ ∀ q ∈ post, q.key ≠ k

/-- The value of `k` after a schedule is what its last writer assigned. -/
theorem run_last {l : List Op} {k : Key} {o : Op} (h : LastWriter l k o) (d : Doc) :
    run l d k = o.val := by
  obtain ⟨pre, post, rfl, hk, hpost⟩ := h
  rw [run_append, run, run_of_none hpost]
  simp [step, hk]

/-- Every list either has a last writer of `k` or no writer of it. -/
theorem exists_last : ∀ (l : List Op) (k : Key),
    (∃ o, LastWriter l k o) ∨ ∀ q ∈ l, q.key ≠ k
  | [], _ => .inr (fun q hq => absurd hq List.not_mem_nil)
  | o :: l, k => by
    rcases exists_last l k with ⟨x, pre, post, he, hk, hpost⟩ | h
    · exact .inl ⟨x, o :: pre, post, by rw [he]; rfl, hk, hpost⟩
    · by_cases hk : o.key = k
      · exact .inl ⟨o, [], l, rfl, hk, h⟩
      · refine .inr fun q hq => ?_
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hk
        · exact h q hq

theorem mem_of_lastWriter {l : List Op} {k : Key} {o : Op} (h : LastWriter l k o) : o ∈ l := by
  obtain ⟨pre, post, rfl, -, -⟩ := h
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-! ## The bridge: last writers are live, and live ops can be last -/

/-- The last writer of `k` in any schedule is live at `k`. -/
theorem last_live {ops l : List Op} (hh : Hist ops) (hp : l.Perm ops)
    (hr : respects l = true) {k : Key} {o : Op} (h : LastWriter l k o) :
    (render ops).live k o := by
  obtain ⟨pre, post, he, hk, hpost⟩ := h
  have hol : o ∈ l := mem_of_lastWriter ⟨pre, post, he, hk, hpost⟩
  refine ⟨⟨hp.mem_iff.1 hol, hk⟩, ?_⟩
  rintro ⟨q, hq, hqk, hqp⟩
  have hql : q ∈ l := hp.mem_iff.2 hq
  rw [he] at hql hr
  rcases List.mem_append.1 hql with hq' | hq'
  · -- `q` comes before `o`, but `o` happened before `q`
    have hno := (List.pairwise_append.1 (respects_pairwise hr)).2.2 q hq' o (List.mem_cons_self ..)
    exact hno (by simpa [Mochi.Fields.hb] using hqp)
  · rcases List.mem_cons.1 hq' with rfl | hq'
    · exact Hist.not_self hh q hq hqp
    · exact hpost q hq' (hqk.trans hk)

/-- Every live writer of `k` is the last writer of `k` in some schedule. This is
where downward closure is used: a transitive sighting of a live op would be a
direct one, so no writer of `k` is in its causal future. -/
theorem live_last {ops : List Op} (hh : Hist ops) {k : Key} {o : Op}
    (hl : (render ops).live k o) :
    ∃ l, l.Perm ops ∧ respects l = true ∧ LastWriter l k o := by
  obtain ⟨⟨hoo, hok⟩, hno⟩ := hl
  have hoo : o ∈ ops := hoo
  -- `B`: `o`'s causal future; `A`: everything else
  have hmemA : ∀ p, p ∈ ops.filter (fun p => !(p.past.contains o.id)) ↔
      p ∈ ops ∧ o.id ∉ p.past := by
    intro p; rw [List.mem_filter]; simp
  have hmemB : ∀ p, p ∈ ops.filter (fun p => p.past.contains o.id) ↔
      p ∈ ops ∧ o.id ∈ p.past := by
    intro p; rw [List.mem_filter]; simp
  have hpermAB : (ops.filter (fun p => !(p.past.contains o.id)) ++
      ops.filter (fun p => p.past.contains o.id)).Perm ops :=
    List.perm_append_comm.trans (List.filter_append_perm _ ops)
  have hoA : o ∈ ops.filter (fun p => !(p.past.contains o.id)) :=
    (hmemA o).2 ⟨hoo, Hist.not_self hh o hoo⟩
  obtain ⟨pre, post, hAe⟩ := List.append_of_mem hoA
  have hpreA : ∀ p, p ∈ pre ++ post → p ∈ ops.filter (fun p => !(p.past.contains o.id)) := by
    intro p hp
    rw [hAe]
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
  have hsubA : (ops.filter (fun p => !(p.past.contains o.id))).Sublist ops := List.filter_sublist
  have hsubPP : (pre ++ post).Sublist ops := by
    refine List.Sublist.trans ?_ hsubA
    rw [hAe]
    exact (List.sublist_cons_self o post).append_left pre
  have hpw := respects_pairwise hh.respects
  -- the permutation: `o` moves to the end of `A`
  have hperm : ((pre ++ post) ++ o :: ops.filter (fun p => p.past.contains o.id)).Perm ops := by
    refine List.Perm.trans ?_ hpermAB
    have hL : ((pre ++ post) ++ o :: ops.filter (fun p => p.past.contains o.id)).Perm
        (o :: (pre ++ (post ++ ops.filter (fun p => p.past.contains o.id)))) := by
      rw [← List.append_assoc]
      exact List.perm_middle
    have hR : (pre ++ o :: (post ++ ops.filter (fun p => p.past.contains o.id))).Perm
        (o :: (pre ++ (post ++ ops.filter (fun p => p.past.contains o.id)))) := List.perm_middle
    have he : ops.filter (fun p => !(p.past.contains o.id)) ++
        ops.filter (fun p => p.past.contains o.id) =
        pre ++ o :: (post ++ ops.filter (fun p => p.past.contains o.id)) := by
      rw [hAe, List.append_assoc]
      rfl
    rw [he]
    exact hL.trans hR.symm
  -- the schedule respects happens-before
  have hrespects : respects ((pre ++ post) ++ o ::
      ops.filter (fun p => p.past.contains o.id)) = true := by
    apply pairwise_respects
    rw [List.pairwise_append]
    refine ⟨hpw.sublist hsubPP, ?_, ?_⟩
    · refine List.Pairwise.cons (fun b hbm hbo => ?_) (hpw.sublist List.filter_sublist)
      -- `b` saw `o`, so `o` cannot have seen `b`
      obtain ⟨hbops, hbpast⟩ := (hmemB b).1 hbm
      exact Hist.asymm hh o hoo b hbops hbpast (by simpa [Mochi.Fields.hb] using hbo)
    · intro a ha b hbm hba
      obtain ⟨haops, hanot⟩ := (hmemA a).1 (hpreA a ha)
      rcases List.mem_cons.1 hbm with rfl | hbm
      · -- `a` is not in `o`'s future, so `a` did not see `o`
        exact hanot (by simpa [Mochi.Fields.hb] using hba)
      · -- a writer in `o`'s future that `a` saw would put `a` in that future
        obtain ⟨hbops, hbpast⟩ := (hmemB b).1 hbm
        exact hanot (Hist.closed hh a haops b hbops
          (by simpa [Mochi.Fields.hb] using hba) o.id hbpast)
  refine ⟨_, hperm, hrespects, pre ++ post, _, rfl, hok, ?_⟩
  -- no op of `o`'s future writes `k`, because `o` is live at `k`
  intro q hq hqk
  obtain ⟨hqops, hqpast⟩ := (hmemB q).1 hq
  exact hno ⟨q, hqops, hqk.trans hok.symm, hqpast⟩

/-! ## The executable listing of serial explanations

`perms` is untrusted; what matters is that everything it lists really is a
permutation, so two distinct values in `specValuesAt` witness two executions,
hence a genuine field conflict. -/

theorem perms_perm : ∀ {l m : List Op}, m ∈ perms l → m.Perm l
  | [], m, h => by
    rw [perms, List.mem_singleton] at h
    exact h ▸ List.Perm.refl _
  | o :: l, m, h => by
    rw [perms, List.mem_flatMap] at h
    obtain ⟨p, hp, hm⟩ := h
    rw [List.mem_map] at hm
    obtain ⟨k, -, rfl⟩ := hm
    refine List.Perm.trans List.perm_middle ?_
    rw [List.take_append_drop]
    exact (perms_perm hp).cons o

/-- A value the listing reports is really the value of some schedule. -/
theorem exec_of_mem_specValuesAt {ops : List Op} {k : Key} {v : Option Val}
    (h : v ∈ specValuesAt ops k) : ∃ d, Exec ops d ∧ d k = v := by
  rw [specValuesAt, List.mem_eraseDups, List.mem_map] at h
  obtain ⟨l, hl, rfl⟩ := h
  rw [List.mem_filter] at hl
  exact ⟨run l emptyDoc, ⟨l, perms_perm hl.1, by simpa using hl.2, rfl⟩, rfl⟩

end Mochi.Fields
