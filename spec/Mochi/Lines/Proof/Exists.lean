import Mochi.Lines.Proof.Zombie

/-!
# Helpers for `exec_exists`

Run the history in its own order, placing each insert right after its
up-context. Every step succeeds: the only real obligation is that the
up-context is before the down-context in the current state. Restricting the
current state to the author's view is a run of the view (`restrict_runs`),
so by the view's uniqueness its live projection is the author's document,
where the two context lines are adjacent. Checked by brute force in
`tools/tomb_exists_check.py`.

Order in a list is `[a, b].Sublist l`.
-/

namespace Mochi.Lines.Proof

open Mochi.Lines

/-! ## Order in a list -/

theorem pair_sublist {α} : ∀ {l : List α} {i : Nat} {a b : α},
    l[i]? = some a → l[i + 1]? = some b → [a, b].Sublist l
  | [], _, _, _, ha, _ => by simp at ha
  | [_], 0, _, _, _, hb => by simp at hb
  | x :: y :: l, 0, a, b, ha, hb => by
    simp at ha hb; subst ha; subst hb
    exact ((List.nil_sublist l).cons_cons _).cons_cons _
  | x :: l, i + 1, a, b, ha, hb => by
    simp only [List.getElem?_cons_succ] at ha hb
    exact (pair_sublist ha hb).cons x

theorem left_of_pair {α} {x y : α} {Q : List α} (hQ : x ∉ Q) :
    ∀ {P : List α}, [y, x].Sublist (P ++ x :: Q) → x ∉ P → y ∈ P
  | [], h, _ => by
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h'⟩
    · exact absurd (h.subset (by simp)) hQ
    · cases hr; exact absurd (h'.subset (by simp)) hQ
  | p :: P, h, hP => by
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, -⟩
    · exact List.mem_cons_of_mem _ (left_of_pair hQ h (fun hx => hP (List.mem_cons_of_mem _ hx)))
    · cases hr; exact List.mem_cons_self ..

theorem right_of_pair {α} {x y : α} {Q : List α} (hQ : x ∉ Q) :
    ∀ {P : List α}, [x, y].Sublist (P ++ x :: Q) → x ∉ P → y ∈ Q
  | [], h, _ => by
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h'⟩
    · exact absurd (h.subset (by simp)) hQ
    · cases hr; exact h'.subset (by simp)
  | p :: P, h, hP => by
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, -⟩
    · exact right_of_pair hQ h (fun hx => hP (List.mem_cons_of_mem _ hx))
    · cases hr; exact absurd (List.mem_cons_self ..) hP

theorem pair_of_left {α} {x y : α} {Q : List α} : ∀ {P : List α}, y ∈ P → [y, x].Sublist (P ++ x :: Q)
  | [], h => by cases h
  | p :: P, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (List.singleton_sublist.2 (by simp)).cons_cons _
    · exact (pair_of_left h).cons p

theorem pair_of_right {α} {x y : α} {P Q : List α} (h : y ∈ Q) : [x, y].Sublist (P ++ x :: Q) :=
  ((List.singleton_sublist.2 h).cons_cons x).trans (List.sublist_append_right P _)

/-! ## Facts about histories -/

theorem hist_basic {ops : List Op} (h : Hist ops) :
    (ops.map (·.id)).Nodup ∧ (∀ c ∈ ops, ∀ i ∈ c.past, i ∈ ops.map (·.id)) ∧
    ops.Pairwise (fun a b => b.id ∉ a.past) ∧ (∀ c ∈ ops, c.id ∉ c.past) := by
  induction h with
  | nil => simp
  | @snoc ops o d _ hfresh hpast _ _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h1, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha b hb e
      rw [List.map_singleton, List.mem_singleton] at hb
      exact hfresh (hb ▸ e ▸ ha)
    · intro c hc i hi
      rw [List.map_append]
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (h2 c hc i hi)
      · rw [List.mem_singleton.1 hc] at hi
        exact List.mem_append_left _ (hpast i hi)
    · rw [List.pairwise_append]
      refine ⟨h3, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.1 hb] at hab
      exact hfresh (h2 a ha _ hab)
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact h4 c hc
      · rw [List.mem_singleton.1 hc]
        exact fun hi => hfresh (hpast _ hi)

theorem respects_of_pairwise : ∀ {l : List Op},
    l.Pairwise (fun a b => b.id ∉ a.past) → respects l = true
  | [], _ => rfl
  | o :: l, h => by
    rw [List.pairwise_cons] at h
    simp only [respects, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun p hp => ?_, respects_of_pairwise h.2⟩
    simp only [hb, Bool.not_eq_true']
    cases hc : o.past.contains p.id
    · rfl
    · exact absurd (List.contains_iff_mem.1 hc) (h.1 p hp)

theorem mem_of_full {d : Doc} {y : OpId} (h : Anchor.atom y ∈ full d) : y ∈ d := by
  simp [full] at h; exact h

/-- H3 for inserts: the author saw the inserts of both context lines. -/
theorem ins_saw_ctx {ops : List Op} (h : Hist ops) :
    ∀ c ∈ ops, ∀ u v, c.raw = .ins u v → ∀ y, (u = .atom y ∨ v = .atom y) →
      y ∈ c.past ∧ y ∈ inserted ops := by
  induction h with
  | nil => intro c hc; cases hc
  | @snoc ops o d _ _ _ _ hs hv ih =>
    intro c hc u v hr y hy
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨h₁, h₂⟩ := ih c hc u v hr y hy
      obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 h₂
      exact ⟨h₁, mem_inserted.2 ⟨p, List.mem_append_left _ hp, hid, hins⟩⟩
    · rw [List.mem_singleton.1 hc] at hr ⊢
      unfold ValidOn at hv
      rw [hr] at hv
      obtain ⟨i, hu, hv⟩ := hv
      have hyd : y ∈ d := by
        rcases hy with rfl | rfl
        · exact mem_of_full (List.mem_of_getElem? hu)
        · exact mem_of_full (List.mem_of_getElem? hv)
      obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 (mem_exec hs.2.1 hyd)
      obtain ⟨hp, hc⟩ := List.mem_filter.1 hp
      refine ⟨hid ▸ List.contains_iff_mem.1 hc, ?_⟩
      exact mem_inserted.2 ⟨p, List.mem_append_left _ hp, hid, hins⟩

/-! ## Steps -/

theorem idx_left {x : Anchor} : ∀ {l₁ : List Anchor} (l₂ : List Anchor), x ∈ l₁ →
    ∃ i, i < l₁.length ∧ (l₁ ++ l₂).idxOf? x = some i
  | [], _, h => by cases h
  | y :: l₁, l₂, h => by
    rw [List.cons_append, List.idxOf?_cons]
    by_cases hy : y = x
    · exact ⟨0, by simp, by simp [hy]⟩
    · have hx : x ∈ l₁ := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hy
        · exact h
      obtain ⟨i, hi, he⟩ := idx_left l₂ hx
      exact ⟨i + 1, by simp; omega, by simp [hy, he]⟩

theorem idx_right {x : Anchor} : ∀ {l₁ : List Anchor} {l₂ : List Anchor}, x ∉ l₁ → x ∈ l₂ →
    ∃ j, l₁.length ≤ j ∧ (l₁ ++ l₂).idxOf? x = some j
  | [], l₂, _, h => by
    obtain ⟨i, -, he⟩ := idx_left [] h
    exact ⟨i, Nat.zero_le _, by simpa using he⟩
  | y :: l₁, l₂, hn, h => by
    rw [List.cons_append, List.idxOf?_cons]
    have hy : y ≠ x := fun e => hn (e ▸ List.mem_cons_self ..)
    obtain ⟨j, hj, he⟩ := idx_right (fun hx => hn (List.mem_cons_of_mem _ hx)) h
    exact ⟨j + 1, by simp; omega, by simp [hy, he]⟩

theorem insertAt_length {α} (c : α) : ∀ (a b : List α), insertAt c a.length (a ++ b) = a ++ c :: b
  | [], b => rfl
  | x :: a, b => by simp [insertAt, insertAt_length c a b]

theorem State.ids_append (a b : State) : (a ++ b).ids = a.ids ++ b.ids := List.map_append

theorem full_split (a b : State) :
    (a ++ b).full = (.start :: a.ids.map .atom) ++ (b.ids.map .atom ++ [.stop]) := by
  simp [State.full, State.ids_append]

/-- An insert may land between a split of the state whose left part holds the
up-context and whose right part holds the down-context. -/
theorem step_ins_mem {o : Op} {u v : Anchor} (hr : o.raw = .ins u v) {a b : State}
    (hc : o.id ∉ (a ++ b).ids) (hnd : (a ++ b).ids.Nodup)
    (hu : u ∈ .start :: a.ids.map .atom) (hv : v ∈ b.ids.map .atom ++ [.stop]) :
    a ++ (o.id, true) :: b ∈ step o (a ++ b) := by
  have hvn : v ∉ .start :: a.ids.map .atom := by
    intro h
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      rcases List.mem_cons.1 h with h | h
      · cases h
      · obtain ⟨z, hz, hzy⟩ := List.mem_map.1 h
        cases hzy
        rw [State.ids_append, List.nodup_append] at hnd
        exact hnd.2.2 _ hz _ hy rfl
    · rw [List.mem_singleton.1 hv] at h
      simp at h
  obtain ⟨i, hi, hei⟩ := idx_left (b.ids.map .atom ++ [.stop]) hu
  obtain ⟨j, hj, hej⟩ := idx_right hvn hv
  rw [← full_split] at hei hej
  have hlen : (Anchor.start :: a.ids.map .atom).length = a.length + 1 := by simp [State.ids]
  rw [hlen] at hi hj
  have hcf : (a ++ b).ids.contains o.id = false := by
    cases h : (a ++ b).ids.contains o.id
    · rfl
    · exact absurd (List.contains_iff_mem.1 h) hc
  unfold step
  rw [hr]
  simp only [hcf, Bool.false_eq_true, ite_false, hei, hej]
  rw [if_pos (show i < j by omega)]
  refine List.mem_map.2 ⟨a.length - i, List.mem_range.2 (by omega), ?_⟩
  rw [show i + (a.length - i) = a.length by omega, insertAt_length]

theorem step_del_mem {o : Op} {x : OpId} (hr : o.raw = .del x) {s : State} (hx : x ∈ s.ids) :
    s.map (fun p => (p.1, p.2 && p.1 != x)) ∈ step o s := by
  unfold step
  rw [hr]
  simpa using hx

theorem runs_snoc : ∀ {l : List Op} {s₀ t t' : State} {o : Op},
    t ∈ runs l s₀ → t' ∈ step o t → t' ∈ runs (l ++ [o]) s₀
  | [], s₀, t, t', o, ht, h => by
    simp only [runs, List.mem_singleton] at ht
    subst ht
    simp [runs, h]
  | p :: l, s₀, t, t', o, ht, h => by
    simp only [List.cons_append, runs, List.mem_flatMap] at ht ⊢
    obtain ⟨s₁, h₁, h₂⟩ := ht
    exact ⟨s₁, h₁, runs_snoc h₂ h⟩

/-! ## Restricting a state to a sub-history -/

def deleted (L : List Op) : List OpId :=
  L.filterMap fun o => match o.raw with | .del x => some x | .ins _ _ => none

theorem mem_deleted {L : List Op} {x : OpId} : x ∈ deleted L ↔ ∃ o ∈ L, o.raw = .del x := by
  unfold deleted
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    cases hr : o.raw with
    | ins u v => rw [hr] at h; cases h
    | del y => rw [hr] at h; cases h; exact ⟨o, ho, hr⟩
  · rintro ⟨o, ho, hr⟩
    exact ⟨o, ho, by rw [hr]⟩

theorem inserted_append (A B : List Op) : inserted (A ++ B) = inserted A ++ inserted B :=
  List.filterMap_append

theorem deleted_append (A B : List Op) : deleted (A ++ B) = deleted A ++ deleted B :=
  List.filterMap_append

theorem inserted_ins {c : Op} {u v : Anchor} (hr : c.raw = .ins u v) : inserted [c] = [c.id] := by
  simp [inserted, hr]

theorem inserted_del {c : Op} {x : OpId} (hr : c.raw = .del x) : inserted [c] = [] := by
  simp [inserted, hr]

theorem deleted_ins {c : Op} {u v : Anchor} (hr : c.raw = .ins u v) : deleted [c] = [] := by
  simp [deleted, hr]

theorem deleted_del {c : Op} {x : OpId} (hr : c.raw = .del x) : deleted [c] = [x] := by
  simp [deleted, hr]

/-- `s` restricted to the lines `L` inserts, each dead iff `L` deletes it. -/
def restrict (L : List Op) (s : State) : State :=
  (s.filter fun p => (inserted L).contains p.1).map fun p => (p.1, !(deleted L).contains p.1)

theorem restrict_nil_ops (s : State) : restrict [] s = [] := by
  simp [restrict, inserted]

theorem restrict_append (L : List Op) (A B : State) :
    restrict L (A ++ B) = restrict L A ++ restrict L B := by
  simp [restrict, List.filter_append]

theorem restrict_cons_out {L : List Op} {y : OpId} {f : Bool} (B : State) (h : y ∉ inserted L) :
    restrict L ((y, f) :: B) = restrict L B := by
  have : (inserted L).contains y = false := by
    cases hc : (inserted L).contains y
    · rfl
    · exact absurd (List.contains_iff_mem.1 hc) h
  simp only [restrict, List.filter_cons, this, Bool.false_eq_true, ite_false]

theorem restrict_cons_in {L : List Op} {y : OpId} {f : Bool} (B : State) (h : y ∈ inserted L) :
    restrict L ((y, f) :: B) = (y, !(deleted L).contains y) :: restrict L B := by
  have : (inserted L).contains y = true := List.contains_iff_mem.2 h
  simp only [restrict, List.filter_cons, this, ite_true, List.map_cons]

theorem restrict_congr {L L' : List Op} : ∀ {X : State},
    (∀ y ∈ X.ids, (inserted L).contains y = (inserted L').contains y ∧
      (deleted L).contains y = (deleted L').contains y) → restrict L X = restrict L' X
  | [], _ => rfl
  | p :: X, h => by
    have hp := h p.1 (List.mem_cons_self ..)
    have ih := restrict_congr (X := X) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold restrict at ih ⊢
    simp only [List.filter_cons, hp.1]
    split
    · simp only [List.map_cons, hp.2, ih]
    · exact ih

theorem mem_restrict_ids {L : List Op} {X : State} {y : OpId} :
    y ∈ (restrict L X).ids ↔ y ∈ X.ids ∧ y ∈ inserted L := by
  simp only [restrict, State.ids, List.map_map, Function.comp_def, List.mem_map, List.mem_filter,
    List.contains_iff_mem]
  constructor
  · rintro ⟨p, ⟨hp, hi⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hi⟩
  · rintro ⟨⟨p, hp, rfl⟩, hi⟩; exact ⟨p, ⟨hp, hi⟩, rfl⟩

theorem restrict_ids_sublist (L : List Op) (X : State) : (restrict L X).ids.Sublist X.ids := by
  simp only [restrict, State.ids, List.map_map, Function.comp_def]
  exact List.filter_sublist.map _

theorem restrict_live (L : List Op) : ∀ X : State,
    (restrict L X).live = X.ids.filter fun y => (inserted L).contains y && !(deleted L).contains y
  | [] => rfl
  | (y, b) :: X => by
    have ih := restrict_live L X
    unfold restrict at ih ⊢
    simp only [State.live, State.ids, List.map_cons, List.filter_cons, List.filterMap_cons] at ih ⊢
    cases h : (inserted L).contains y <;> cases h' : (deleted L).contains y <;>
      simp only [h, h', ih, List.map_cons, List.filterMap_cons, Bool.false_eq_true, ite_false,
        ite_true, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and,
        Bool.true_and, List.filter_cons] <;> rfl

theorem anchor_restrict {L : List Op} {X : State} {u : Anchor} (h : u ∈ X.ids.map .atom)
    (hy : ∀ y, u = .atom y → y ∈ inserted L) : u ∈ (restrict L X).ids.map .atom := by
  obtain ⟨y, hyX, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨y, mem_restrict_ids.2 ⟨hyX, hy y rfl⟩, rfl⟩

theorem full_mid (A B : State) (y : OpId) (f : Bool) :
    (A ++ (y, f) :: B).full = (.start :: A.ids.map .atom) ++ .atom y :: (B.ids.map .atom ++ [.stop]) := by
  simp [State.full, State.ids]

/-- Restricting a state in which every insert of `L` sits between its context
lines gives a run of `L`. -/
theorem restrict_runs {s : State} (hnd : s.ids.Nodup) {L : List Op}
    (hins : ∀ L₁ c L₂ u v, L = L₁ ++ c :: L₂ → c.raw = .ins u v →
      c.id ∉ inserted L₁ ∧ c.id ∈ s.ids ∧ (∀ y, u = .atom y → y ∈ inserted L₁) ∧
      (∀ y, v = .atom y → y ∈ inserted L₁) ∧
      [u, .atom c.id].Sublist s.full ∧ [.atom c.id, v].Sublist s.full)
    (hdel : ∀ L₁ c L₂ x, L = L₁ ++ c :: L₂ → c.raw = .del x → x ∈ inserted L₁) :
    ∀ L₂ L₁, L = L₁ ++ L₂ → restrict L s ∈ runs L₂ (restrict L₁ s) := by
  have ins_sub : ∀ L₁ R, L = L₁ ++ R → ∀ y ∈ inserted L₁, y ∈ s.ids := by
    intro L₁ R hL y hy
    obtain ⟨p, hp, rfl, u, v, hr⟩ := mem_inserted.1 hy
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    exact (hins A p (B ++ R) u v (by simp [hL]) hr).2.1
  have del_sub : ∀ L₁ R, L = L₁ ++ R → ∀ x ∈ deleted L₁, x ∈ inserted L₁ := by
    intro L₁ R hL x hx
    obtain ⟨p, hp, hr⟩ := mem_deleted.1 hx
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    have := hdel A p (B ++ R) x (by simp [hL]) hr
    rw [inserted_append]; exact List.mem_append_left _ this
  intro L₂
  induction L₂ with
  | nil =>
    intro L₁ hL
    rw [List.append_nil] at hL; subst hL
    simp [runs]
  | cons c L₂ ih =>
    intro L₁ hL
    simp only [runs, List.mem_flatMap]
    refine ⟨restrict (L₁ ++ [c]) s, ?_, ih (L₁ ++ [c]) (by simp [hL])⟩
    cases hr : c.raw with
    | del x =>
      have hx := hdel L₁ c L₂ x hL hr
      have he : restrict (L₁ ++ [c]) s = (restrict L₁ s).map (fun p => (p.1, p.2 && p.1 != x)) := by
        simp only [restrict, inserted_append, deleted_append, inserted_del hr, deleted_del hr,
          List.append_nil, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro p _
        simp only [List.contains_append, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.not_or, bne]
      rw [he]
      exact step_del_mem hr (mem_restrict_ids.2 ⟨ins_sub L₁ _ hL x hx, hx⟩)
    | ins u v =>
      obtain ⟨hcn, hcs, hu, hv, heu, hev⟩ := hins L₁ c L₂ u v hL hr
      obtain ⟨f, hf⟩ := mem_ids.1 hcs
      obtain ⟨A, B, hs⟩ : ∃ A B : State, s = A ++ (c.id, f) :: B := List.append_of_mem hf
      have hnd' := hnd
      rw [hs, State.ids_append] at hnd'
      simp only [State.ids, List.map_cons] at hnd'
      rw [List.nodup_append] at hnd'
      have hcA : c.id ∉ A.ids := fun h => hnd'.2.2 _ h _ (List.mem_cons_self ..) rfl
      have hcB : c.id ∉ B.ids := (List.nodup_cons.1 hnd'.2.1).1
      have hP : Anchor.atom c.id ∉ (.start :: A.ids.map .atom) := by
        intro h
        rcases List.mem_cons.1 h with h | h
        · cases h
        · obtain ⟨y, hy, he⟩ := List.mem_map.1 h
          cases he; exact hcA hy
      have hQ : Anchor.atom c.id ∉ (B.ids.map .atom ++ [.stop]) := by
        intro h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨y, hy, he⟩ := List.mem_map.1 h
          cases he; exact hcB hy
        · cases List.mem_singleton.1 h
      rw [hs, full_mid] at heu hev
      have hu' := left_of_pair hQ heu hP
      have hv' := right_of_pair hQ hev hP
      have e1 : restrict L₁ s = restrict L₁ A ++ restrict L₁ B := by
        rw [hs, restrict_append, restrict_cons_out _ hcn]
      have hcd : c.id ∉ deleted L₁ := fun h => hcn (del_sub L₁ _ hL _ h)
      have e2 : restrict (L₁ ++ [c]) s = restrict L₁ A ++ (c.id, true) :: restrict L₁ B := by
        have hsame : ∀ X : State, c.id ∉ X.ids → restrict (L₁ ++ [c]) X = restrict L₁ X := by
          intro X hX
          apply restrict_congr
          intro y hy
          have hne : y ≠ c.id := fun e => hX (e ▸ hy)
          simp [inserted_append, deleted_append, inserted_ins hr, deleted_ins hr, List.contains_append, hne]
        rw [hs, restrict_append, restrict_cons_in _ (by rw [inserted_append, inserted_ins hr]; simp),
          hsame A hcA, hsame B hcB]
        simp [deleted_append, deleted_ins hr, List.contains_iff_mem, hcd]
      rw [e1, e2]
      apply step_ins_mem hr
      · rw [← e1]; intro h; exact hcn (mem_restrict_ids.1 h).2
      · rw [← e1]; exact (restrict_ids_sublist _ _).nodup (hs ▸ hnd)
      · rcases List.mem_cons.1 hu' with h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (anchor_restrict h hu)
      · rcases List.mem_append.1 hv' with h | h
        · exact List.mem_append_left _ (anchor_restrict h hv)
        · exact List.mem_append_right _ h

theorem restrict_runs_all {s : State} (hnd : s.ids.Nodup) {L : List Op}
    (hins : ∀ L₁ c L₂ u v, L = L₁ ++ c :: L₂ → c.raw = .ins u v →
      c.id ∉ inserted L₁ ∧ c.id ∈ s.ids ∧ (∀ y, u = .atom y → y ∈ inserted L₁) ∧
      (∀ y, v = .atom y → y ∈ inserted L₁) ∧
      [u, .atom c.id].Sublist s.full ∧ [.atom c.id, v].Sublist s.full)
    (hdel : ∀ L₁ c L₂ x, L = L₁ ++ c :: L₂ → c.raw = .del x → x ∈ inserted L₁) :
    restrict L s ∈ runs L [] := by
  have := restrict_runs hnd hins hdel L [] rfl
  rwa [restrict_nil_ops] at this

/-! ## Running a history in its own order -/

/-- In a list where no op is in the past of an earlier one, an op that `c`
saw comes before `c`. -/
theorem earlier {V L₁ L₂ : List Op} {c p : Op} (hV : V = L₁ ++ c :: L₂)
    (ho : V.Pairwise (fun a b => b.id ∉ a.past)) (hirr : c.id ∉ c.past)
    (hp : p ∈ V) (hpc : p.id ∈ c.past) : p ∈ L₁ := by
  subst hV
  rcases List.mem_append.1 hp with h | h
  · exact h
  · rcases List.mem_cons.1 h with rfl | h
    · exact absurd hpc hirr
    · exact absurd hpc ((List.pairwise_cons.1 (List.pairwise_append.1 ho).2.1).1 p h)

theorem ids_mid (a b : State) (p : OpId × Bool) : (a ++ p :: b).ids = a.ids ++ p.1 :: b.ids := by
  simp [State.ids]

theorem full_sublist_mid (a b : State) (y : OpId) (f : Bool) :
    (a ++ b).full.Sublist (a ++ (y, f) :: b).full := by
  rw [full_split, full_mid]
  exact (List.sublist_cons_self _ _).append_left _

/-- Running a history in its own order, each insert placed right after its
up-context, succeeds, and every insert ends up between its context lines. -/
theorem hist_run {ops : List Op} (h : Hist ops) : ∃ s ∈ runs ops [], s.ids.Nodup ∧
    (∀ y, y ∈ s.ids ↔ y ∈ inserted ops) ∧
    (∀ c ∈ ops, ∀ u v, c.raw = .ins u v →
      [u, .atom c.id].Sublist s.full ∧ [.atom c.id, v].Sublist s.full) := by
  induction h with
  | nil => exact ⟨[], by simp [runs], List.nodup_nil, by simp [State.ids, inserted], by simp⟩
  | @snoc ops o d h' hfresh _ hclos hs hv ih =>
    obtain ⟨s, hrun, hnd, hids, hedge⟩ := ih
    obtain ⟨hn1, -, hord, hirr⟩ := hist_basic h'
    have hos : o.id ∉ s.ids := by
      intro hc
      obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 ((hids _).1 hc)
      exact hfresh (hpid ▸ List.mem_map_of_mem hp)
    cases hr : o.raw with
    | del x =>
      have hx : x ∈ s.ids := by
        unfold ValidOn at hv; rw [hr] at hv
        obtain ⟨p, hp, hid, hins⟩ := mem_inserted.1 (mem_exec hs.2.1 hv)
        exact (hids x).2 (mem_inserted.2 ⟨p, (List.mem_filter.1 hp).1, hid, hins⟩)
      have hid : State.ids (s.map fun p => (p.1, p.2 && p.1 != x)) = s.ids := by
        simp [State.ids, List.map_map, Function.comp_def]
      have hfull : State.full (s.map fun p => (p.1, p.2 && p.1 != x)) = s.full := by
        simp only [State.full, hid]
      refine ⟨_, runs_snoc hrun (step_del_mem hr hx), ?_, ?_, ?_⟩
      · rw [hid]; exact hnd
      · intro y; rw [hid, hids, inserted_append, inserted_del hr, List.append_nil]
      · intro c hc u v hcr
        rw [hfull]
        rcases List.mem_append.1 hc with hc | hc
        · exact hedge c hc u v hcr
        · rw [List.mem_singleton.1 hc, hr] at hcr; cases hcr
    | ins u v =>
      -- The author's view, and the current state restricted to it.
      have hVsub : (ops.filter fun p => o.past.contains p.id).Sublist ops := List.filter_sublist
      generalize hVdef : ops.filter (fun p => o.past.contains p.id) = V at hVsub hs
      have hVord := hord.sublist hVsub
      have hVnd : (V.map (·.id)).Nodup := (hVsub.map _).nodup hn1
      have hcV : ∀ c ∈ V, c ∈ ops ∧ c.id ∈ o.past := by
        intro c hc
        rw [← hVdef] at hc
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
        exact ⟨h1, List.contains_iff_mem.1 h2⟩
      have hseen : ∀ L₁ c L₂, V = L₁ ++ c :: L₂ → ∀ y, y ∈ c.past → y ∈ inserted ops →
          y ∈ inserted L₁ := by
        intro L₁ c L₂ hV y hyc hy
        obtain ⟨p, hp, rfl, hins⟩ := mem_inserted.1 hy
        have hc := hcV c (by rw [hV]; simp)
        have hpV : p ∈ V := by
          rw [← hVdef]
          exact List.mem_filter.2 ⟨hp, List.contains_iff_mem.2 (hclos c hc.1 hc.2 _ hyc)⟩
        exact mem_inserted.2 ⟨p, earlier hV hVord (hirr c hc.1) hpV hyc, rfl, hins⟩
      have hrest : restrict V s ∈ runs V [] := by
        apply restrict_runs_all hnd
        · intro L₁ c L₂ u' v' hV hcr
          have hc := hcV c (by rw [hV]; simp)
          refine ⟨?_, (hids _).2 (mem_inserted.2 ⟨c, hc.1, rfl, u', v', hcr⟩), ?_, ?_,
            (hedge c hc.1 u' v' hcr).1, (hedge c hc.1 u' v' hcr).2⟩
          · intro hm
            obtain ⟨p, hp, hpid, -⟩ := mem_inserted.1 hm
            have hnd2 : (L₁.map (·.id) ++ (c :: L₂).map (·.id)).Nodup := by
              rw [← List.map_append, ← hV]; exact hVnd
            exact (List.nodup_append.1 hnd2).2.2 _ (List.mem_map_of_mem hp) _
              (List.mem_cons_self ..) hpid
          · intro y hy
            have := ins_saw_ctx h' c hc.1 u' v' hcr y (.inl hy)
            exact hseen L₁ c L₂ hV y this.1 this.2
          · intro y hy
            have := ins_saw_ctx h' c hc.1 u' v' hcr y (.inr hy)
            exact hseen L₁ c L₂ hV y this.1 this.2
        · intro L₁ c L₂ x hV hcr
          have hc := hcV c (by rw [hV]; simp)
          have := del_saw_ins h' c hc.1 x hcr
          exact hseen L₁ c L₂ hV x this.1 this.2
      -- By the view's uniqueness, the restriction is the author's document.
      have hd : (restrict V s).live = d :=
        hs.2.2 _ ⟨V, List.Perm.refl _, respects_of_pairwise hVord, _, hrest, rfl⟩
      have hsub : (full d).Sublist s.full := by
        rw [← hd, restrict_live]
        exact ((List.filter_sublist.map _).append_right _).cons_cons _
      unfold ValidOn at hv
      rw [hr] at hv
      obtain ⟨i, hu, hv⟩ := hv
      have huv := (pair_sublist hu hv).trans hsub
      -- Split the state after the up-context.
      have hsplit : ∃ a b : State, s = a ++ b ∧ u ∈ .start :: a.ids.map .atom ∧
          v ∈ b.ids.map .atom ++ [.stop] := by
        cases u with
        | stop =>
          have := right_of_pair (P := Anchor.start :: s.ids.map Anchor.atom) (Q := []) (by simp) huv (by simp)
          cases this
        | start =>
          refine ⟨[], s, rfl, List.mem_cons_self .., ?_⟩
          exact right_of_pair (P := []) (by simp) huv (by simp)
        | atom y =>
          have hy : y ∈ s.ids := by
            have := huv.subset (List.mem_cons_self ..)
            simpa [State.full] using this
          obtain ⟨f, hf⟩ := mem_ids.1 hy
          obtain ⟨A, B, rfl⟩ : ∃ A B : State, s = A ++ (y, f) :: B := List.append_of_mem hf
          have hnd' := hnd
          rw [ids_mid, List.nodup_append] at hnd'
          have hyA : y ∉ A.ids := fun h => hnd'.2.2 _ h _ (List.mem_cons_self ..) rfl
          have hyB : y ∉ B.ids := (List.nodup_cons.1 hnd'.2.1).1
          rw [full_mid] at huv
          refine ⟨A ++ [(y, f)], B, by simp, ?_, ?_⟩
          · simp [State.ids]
          · refine right_of_pair ?_ huv ?_
            · intro h
              rcases List.mem_append.1 h with h | h
              · obtain ⟨z, hz, he⟩ := List.mem_map.1 h
                cases he; exact hyB hz
              · cases List.mem_singleton.1 h
            · intro h
              rcases List.mem_cons.1 h with h | h
              · cases h
              · obtain ⟨z, hz, he⟩ := List.mem_map.1 h
                cases he; exact hyA hz
      obtain ⟨a, b, rfl, hua, hvb⟩ := hsplit
      refine ⟨a ++ (o.id, true) :: b, runs_snoc hrun (step_ins_mem hr hos hnd hua hvb), ?_, ?_, ?_⟩
      · rw [ids_mid]
        refine List.perm_middle.nodup_iff.2 (List.nodup_cons.2 ⟨?_, ?_⟩)
        · rw [← State.ids_append]; exact hos
        · rw [← State.ids_append]; exact hnd
      · intro y
        have hy := hids y
        rw [State.ids_append] at hy
        rw [ids_mid, inserted_append, inserted_ins hr]
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        rw [← hy, List.mem_append]
        constructor
        · rintro (h | h | h)
          · exact .inl (.inl h)
          · exact .inr h
          · exact .inl (.inr h)
        · rintro ((h | h) | h)
          · exact .inl h
          · exact .inr (.inr h)
          · exact .inr (.inl h)
      · intro c hc u' v' hcr
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨h1, h2⟩ := hedge c hc u' v' hcr
          exact ⟨h1.trans (full_sublist_mid a b _ _), h2.trans (full_sublist_mid a b _ _)⟩
        · rw [List.mem_singleton.1 hc] at hcr ⊢
          rw [hr] at hcr
          cases hcr
          rw [full_mid]
          exact ⟨pair_of_left hua, pair_of_right hvb⟩

end Mochi.Lines.Proof
