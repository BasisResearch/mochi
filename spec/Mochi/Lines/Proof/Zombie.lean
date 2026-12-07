import Mochi.Lines.Graggle

/-!
# Helpers for `zombie_iff` and `alive_iff_live`

The one history fact needed (H3 for deletes): every delete of `x` saw an
insert of `x`, i.e. `x` is inserted and `x ∈ q.past`.
-/

namespace Mochi.Lines.Proof

open Mochi.Lines

theorem mem_inserted {ops : List Op} {x : OpId} :
    x ∈ inserted ops ↔ ∃ o ∈ ops, o.id = x ∧ ∃ u v, o.raw = .ins u v := by
  unfold inserted
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    refine ⟨o, ho, ?_⟩
    cases hr : o.raw with
    | ins u v => rw [hr] at h; exact ⟨Option.some.inj h, u, v, rfl⟩
    | del y => rw [hr] at h; cases h
  · rintro ⟨o, ho, rfl, u, v, hr⟩
    exact ⟨o, ho, by rw [hr]⟩

theorem mem_insertAt {α} {c y : α} : ∀ {k : Nat} {d : List α}, y ∈ insertAt c k d → y = c ∨ y ∈ d
  | 0, d, h => by
    rcases List.mem_cons.1 h with h | h
    · exact .inl h
    · exact .inr h
  | _ + 1, [], h => .inl (List.mem_singleton.1 h)
  | k + 1, x :: d, h => by
    rcases List.mem_cons.1 h with h | h
    · exact .inr (h ▸ List.mem_cons_self ..)
    · rcases mem_insertAt h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_ids {s : State} {y : OpId} : y ∈ s.ids ↔ ∃ b, (y, b) ∈ s := by
  unfold State.ids
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨b, h⟩
  · rintro ⟨b, h⟩; exact ⟨_, h, rfl⟩

theorem mem_live {s : State} {y : OpId} (h : y ∈ s.live) : y ∈ s.ids := by
  unfold State.live at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨a, b⟩, hp, he⟩ := h
  cases b with
  | true => cases he; exact mem_ids.2 ⟨true, hp⟩
  | false => cases he

theorem mem_step {o : Op} {s s' : State} {y : OpId} (hd : s' ∈ step o s) (hy : y ∈ s'.ids) :
    y ∈ s.ids ∨ (y = o.id ∧ ∃ u v, o.raw = .ins u v) := by
  unfold step at hd
  split at hd
  · rename_i u v hr
    split at hd
    · cases hd
    · split at hd
      · split at hd
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hd
          obtain ⟨b, hb⟩ := mem_ids.1 hy
          rcases mem_insertAt hb with h | h
          · cases h; exact .inr ⟨rfl, u, v, hr⟩
          · exact .inl (mem_ids.2 ⟨b, h⟩)
        · cases hd
      · cases hd
  · split at hd
    · rw [List.mem_singleton.1 hd] at hy
      obtain ⟨b, hb⟩ := mem_ids.1 hy
      obtain ⟨⟨a, b'⟩, hp, he⟩ := List.mem_map.1 hb
      cases he
      exact .inl (mem_ids.2 ⟨b', hp⟩)
    · cases hd

theorem mem_runs : ∀ {l : List Op} {s₀ s : State} {y : OpId},
    s ∈ runs l s₀ → y ∈ s.ids → y ∈ s₀.ids ∨ y ∈ inserted l
  | [], s₀, s, y, hd, hy => by
    simp only [runs, List.mem_singleton] at hd
    subst hd
    exact .inl hy
  | o :: l, s₀, s, y, hd, hy => by
    simp only [runs, List.mem_flatMap] at hd
    obtain ⟨s₁, h₁, h₂⟩ := hd
    rcases mem_runs h₂ hy with h | h
    · rcases mem_step h₁ h with h | ⟨rfl, u, v, hr⟩
      · exact .inl h
      · exact .inr (mem_inserted.2 ⟨o, List.mem_cons_self .., rfl, u, v, hr⟩)
    · obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 h
      exact .inr (mem_inserted.2 ⟨p, List.mem_cons_of_mem _ hp, hid, hins⟩)

theorem mem_exec {ops : List Op} {d : Doc} {y : OpId} (he : Exec ops d) (hy : y ∈ d) :
    y ∈ inserted ops := by
  obtain ⟨l, hl, -, s, hs, rfl⟩ := he
  rcases mem_runs hs (mem_live hy) with h | h
  · cases h
  · obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 h
    exact mem_inserted.2 ⟨p, hl.subset hp, hid, hins⟩

/-- H3 for deletes: a delete of `x` saw an insert of `x`. -/
theorem del_saw_ins {ops : List Op} (h : Hist ops) :
    ∀ q ∈ ops, ∀ x, q.raw = .del x → x ∈ q.past ∧ x ∈ inserted ops := by
  induction h with
  | nil => intro q hq; cases hq
  | @snoc ops o d _ _ _ _ hs hv ih =>
    intro q hq x hx
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h₁, h₂⟩ := ih q hq x hx
      obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 h₂
      exact ⟨h₁, mem_inserted.2 ⟨p, List.mem_append_left _ hp, hid, hins⟩⟩
    · rw [List.mem_singleton.1 hq] at hx ⊢
      unfold ValidOn at hv
      rw [hx] at hv
      obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 (mem_exec hs.2.1 hv)
      obtain ⟨hp, hc⟩ := List.mem_filter.1 hp
      refine ⟨hid ▸ List.contains_iff_mem.1 hc, ?_⟩
      exact mem_inserted.2 ⟨p, List.mem_append_left _ hp, hid, hins⟩

/-- The edge an insert creates into its own line. -/
theorem own_edge_mem {ops : List Op} {i : Op} {u v : Anchor} (hi : i ∈ ops)
    (hr : i.raw = .ins u v) : (⟨u, .atom i.id, i⟩ : Edge) ∈ edges ops := by
  unfold edges
  rw [List.mem_flatMap]
  exact ⟨i, hi, by rw [hr]; exact List.mem_cons_self ..⟩

/-- The edge an insert with down-context `atom x` creates into `x`. -/
theorem down_edge_mem {ops : List Op} {p : Op} {u : Anchor} {x : OpId} (hp : p ∈ ops)
    (hr : p.raw = .ins u (.atom x)) : (⟨.atom p.id, .atom x, p⟩ : Edge) ∈ edges ops := by
  unfold edges
  rw [List.mem_flatMap]
  exact ⟨p, hp, by rw [hr]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

/-- Every edge into `x` is an insert's own edge (the insert has id `x`) or a
down-context edge of an insert `ins _ (atom x)`. -/
theorem mem_incoming {ops : List Op} {x : OpId} {e : Edge} (he : e ∈ incoming ops x) :
    e.dst = .atom x ∧ e.creator ∈ ops ∧
    ((e.creator.id = x ∧ ∃ u v, e.creator.raw = .ins u v) ∨
     ∃ u, e.creator.raw = .ins u (.atom x)) := by
  unfold incoming at he
  obtain ⟨he, hdst⟩ := List.mem_filter.1 he
  have hdst : e.dst = .atom x := of_decide_eq_true hdst
  refine ⟨hdst, ?_⟩
  unfold edges at he
  obtain ⟨o, ho, he⟩ := List.mem_flatMap.1 he
  cases hr : o.raw with
  | ins u v =>
    rw [hr] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨ho, .inl ⟨by simpa using hdst, u, v, hr⟩⟩
    · rw [List.mem_singleton.1 he] at hdst ⊢
      exact ⟨ho, .inr ⟨u, by rw [hr]; simp at hdst; rw [hdst]⟩⟩
  | del y => rw [hr] at he; cases he

theorem mem_incoming_of {ops : List Op} {x : OpId} {e : Edge} (he : e ∈ edges ops)
    (hd : e.dst = .atom x) : e ∈ incoming ops x :=
  List.mem_filter.2 ⟨he, by rw [hd]; exact beq_self_eq_true _⟩

theorem dead_iff {ops : List Op} {x : OpId} {e : Edge} (hd : e.dst = .atom x) :
    e.dead ops = true ↔ ∃ q ∈ ops, q.raw = .del x ∧ e.creator.id ∈ q.past := by
  unfold Edge.dead
  rw [hd]
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, hb, List.contains_iff_mem]

theorem zombie_true {ops : List Op} :
    zombie ops = true ↔ ∃ x, (∃ o ∈ ops, o.raw = .del x) ∧
      ∃ p ∈ ops, ∃ u, p.raw = .ins u (.atom x) ∧
        ¬ ∃ q ∈ ops, q.raw = .del x ∧ p.id ∈ q.past := by
  unfold zombie
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, h⟩
    cases hr : o.raw with
    | ins _ _ => rw [hr] at h; cases h
    | del x =>
      rw [hr] at h
      obtain ⟨p, hp, h⟩ := List.any_eq_true.1 h
      cases hpr : p.raw with
      | del _ => rw [hpr] at h; cases h
      | ins u v =>
        cases v with
        | start => rw [hpr] at h; cases h
        | stop => rw [hpr] at h; cases h
        | atom y =>
          rw [hpr] at h
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false,
            hb, List.contains_iff_mem] at h
          obtain ⟨⟨rfl, -⟩, hn⟩ := h
          refine ⟨y, ⟨o, ho, hr⟩, p, hp, u, hpr, ?_⟩
          rintro ⟨q, hq, hqr, hpq⟩
          have := hn q hq
          simp [hqr, hpq] at this
  · rintro ⟨x, ⟨o, ho, hr⟩, p, hp, u, hpr, hn⟩
    refine ⟨o, ho, ?_⟩
    rw [hr]
    refine List.any_eq_true.2 ⟨p, hp, ?_⟩
    rw [hpr]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false,
      hb, List.contains_iff_mem]
    refine ⟨⟨trivial, ?_⟩, fun q hq hc => hn ⟨q, hq, hc⟩⟩
    cases hc : o.past.contains p.id
    · rfl
    · exact absurd ⟨o, ho, hr, List.contains_iff_mem.1 hc⟩ hn

theorem graggleZombie_true {ops : List Op} :
    graggleZombie ops = true ↔ ∃ x ∈ inserted ops,
      (∃ e ∈ incoming ops x, e.dead ops = true) ∧ ∃ e ∈ incoming ops x, e.dead ops = false := by
  unfold graggleZombie
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']

end Mochi.Lines.Proof
