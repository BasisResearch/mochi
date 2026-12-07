import Mochi.Impl.Agent.Decls
import Mochi.Lines.Proof.Exists
import Mochi.Lines.Main
import Mochi.Impl.LinesFlatten

/-!
# C14 P5: `DeclS1Span` (declaration-level S1 on graggles), proved

**`DeclS1` as first stated is false.** Counterexample, well formed under the
tombstone spec (`tools/decl_stale_cex.py`). Lines `a w w2 b`, declaration
`X = [a, b]`. The change's past `S` deletes `w` and `w2`, so `X` is contiguous
in `S`'s document `[a, b]`. Two unseen ops follow:
- one saw `a w w2 b` and inserts `z` between `w` and `w2`;
- one saw `z` and deletes `w2`, so no zombie.

No unseen op deletes or anchors on `a` or `b`, yet `main` is `[a, z, b]`.

**Restated and proved** (`declS1Span : DeclS1Span`): the read set is the
declaration's *span*, its lines plus every line, live or dead, that `S`'s
graggle orders between its first and last line. Brute force first:
`tools/decl_span_check.py` (a generator aimed at the counterexample's shape)
finds the plain version false 2,695 times (in 923,430 untouched cases) and the span version never,
in 889,721.

The proof, at the graggle level:
1. `hist_sub` (H4): `S`, downward closed in `H`, is a history, so
   `graggle_iff_spec` applies to it.
2. `ds_inv`, the key lemma: every line `H`'s graggle orders between `X`'s ends
   is in the span. Add `H`'s ops to `S` one at a time. An unseen insert `c`
   between `u` and `v` is fresh, so a new path through it means `a ⇝ u` and
   `v ⇝ b` already. Its author's clean view orders `u` before `v`, so `u` was
   already between `a` and `b`, hence in the span: excluded.
3. `ds_alive_H`: `X`'s lines stay alive (no unseen op deletes them or adds an
   edge into them). `ds_alive_S`: a line alive in `H` and inserted in `S` is
   alive in `S`.
4. The lines of `main` between `X`'s ends are in the span (2), alive in `S`
   (3), so lines of `S`'s document between `X`'s ends, so in `X`. Both lists
   are sorted by reachability: `eq_of_pairwise`.
-/

namespace Mochi.Impl.Agent

open Mochi.Lines

/-! ## The restated statement -/

/-- The span of a block `X` of `S`'s document: its lines, and every line `S`'s
graggle orders between its first and last line, live or dead. -/
def InSpan (S : List Op) (X : List OpId) (y : OpId) : Prop :=
  y ∈ X ∨ (y ∈ inserted S ∧ ∃ a b, X.head? = some a ∧ X.getLast? = some b ∧
    Reach S (.atom a) (.atom y) ∧ Reach S (.atom y) (.atom b))

/-- `DeclS1Span`: as `DeclS1`, but no op outside `S` may delete or anchor on
any line of `X`'s span (not only its live lines). -/
def DeclS1Span : Prop :=
  ∀ (H S : List Op) (d d' : Doc) (X : List OpId), Hist H → List.Sublist S H →
    (∀ o ∈ S, ∀ p ∈ H, p.id ∈ o.past → p ∈ S) →
    SpecDenotes S d → SpecDenotes H d' → X ≠ [] → (∃ i, X = (d.drop i).take X.length) →
    (∀ o ∈ H, o ∉ S → ∀ y, InSpan S X y → y ∉ opAtoms o) → SameBlock d d' X

/-! ## H4: downward-closed sublists of histories are histories -/

/-- Filtering a sublist that contains every element satisfying `P`. -/
theorem filter_sublist_eq {α : Type} {P : α → Bool} :
    ∀ {S A : List α}, S.Sublist A → (∀ p ∈ A, P p = true → p ∈ S) → A.Nodup → A.filter P = S.filter P
  | _, [], h, _, _ => by rw [List.eq_nil_of_sublist_nil h]
  | S, a :: A, h, hP, hnd => by
    have hA : A.Nodup := (List.nodup_cons.1 hnd).2
    have ha : a ∉ A := (List.nodup_cons.1 hnd).1
    cases h with
    | cons _ h' =>
      -- `a ∉ S`, so `P a = false`
      have hPa : P a = false := by
        cases hp : P a with
        | false => rfl
        | true => exact absurd (h'.subset (hP a (List.mem_cons_self ..) hp)) ha
      rw [List.filter_cons, hPa]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact filter_sublist_eq h' (fun p hp hpp => by
        have := hP p (List.mem_cons_of_mem _ hp) hpp
        exact this) hA
    | cons_cons _ h' =>
      rw [List.filter_cons, List.filter_cons]
      split
      · congr 1
        refine filter_sublist_eq h' (fun p hp hpp => ?_) hA
        rcases List.mem_cons.1 (hP p (List.mem_cons_of_mem _ hp) hpp) with rfl | h
        · exact absurd hp ha
        · exact h
      · refine filter_sublist_eq h' (fun p hp hpp => ?_) hA
        rcases List.mem_cons.1 (hP p (List.mem_cons_of_mem _ hp) hpp) with rfl | h
        · exact absurd hp ha
        · exact h

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map h.2⟩

theorem sublist_single {α : Type} {l : List α} {a : α} (h : l.Sublist [a]) : l = [] ∨ l = [a] := by
  cases h with
  | cons _ h => exact .inl (List.eq_nil_of_sublist_nil h)
  | cons_cons _ h => exact .inr (by rw [List.eq_nil_of_sublist_nil h])

/-- **H4.** A downward-closed sublist of a well-formed history is one. -/
theorem hist_sub : ∀ {H : List Op}, Hist H → ∀ {S : List Op}, S.Sublist H →
    (∀ o ∈ S, ∀ p ∈ H, p.id ∈ o.past → p ∈ S) → Hist S := by
  intro H h
  induction h with
  | nil => intro S hs _; rw [List.eq_nil_of_sublist_nil hs]; exact .nil
  | @snoc A o d hA hfresh hpast hcl hspec hvalid ih =>
    intro S hs hd
    have hids := (Proof.hist_basic (Hist.snoc hA hfresh hpast hcl hspec hvalid)).1
    have hidsA := (Proof.hist_basic hA).1
    rw [List.sublist_append_iff] at hs
    obtain ⟨S₁, S₂, rfl, h1, h2⟩ := hs
    -- `o` is not in `A` (fresh id)
    have hoA : o ∉ A := fun h => hfresh (List.mem_map_of_mem h)
    have hclS₁ : ∀ q ∈ S₁, ∀ p ∈ A, p.id ∈ q.past → p ∈ S₁ := by
      intro q hq p hp hpq
      rcases List.mem_append.1 (hd q (List.mem_append_left _ hq) p (List.mem_append_left _ hp) hpq) with h | h
      · exact h
      · have := h2.subset h
        rw [List.mem_singleton] at this
        subst this; exact absurd hp hoA
    have IH := ih h1 hclS₁
    rcases sublist_single h2 with rfl | rfl
    · simpa using IH
    · refine .snoc IH (fun h => hfresh (List.map_subset _ h1.subset h)) ?_ ?_ ?_ hvalid
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hpast i hi)
        rcases List.mem_append.1 (hd o (List.mem_append_right _ (List.mem_singleton_self _)) p
          (List.mem_append_left _ hp) hi) with h | h
        · exact List.mem_map_of_mem h
        · rw [List.mem_singleton] at h; subst h; exact absurd hp hoA
      · exact fun p hp => hcl p (h1.subset hp)
      · have : A.filter (fun p => o.past.contains p.id) = S₁.filter (fun p => o.past.contains p.id) := by
          refine filter_sublist_eq h1 (fun p hp hpp => ?_) (nodup_of_map hidsA)
          rcases List.mem_append.1 (hd o (List.mem_append_right _ (List.mem_singleton_self _)) p
            (List.mem_append_left _ hp) (List.contains_iff_mem.1 hpp)) with h | h
          · exact h
          · rw [List.mem_singleton] at h; subst h; exact absurd hp hoA
        rw [← this]; exact hspec

/-! ## Graph facts -/

theorem ds_mem_edges {L : List Op} {e : Edge} : e ∈ edges L ↔
    ∃ o ∈ L, ∃ u v, o.raw = .ins u v ∧ (e = ⟨u, .atom o.id, o⟩ ∨ e = ⟨.atom o.id, v, o⟩) := by
  unfold edges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, he⟩
    cases hr : o.raw with
    | ins u v =>
      rw [hr] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact ⟨o, ho, u, v, hr, he⟩
    | del _ => rw [hr] at he; cases he
  · rintro ⟨o, ho, u, v, hr, he⟩
    refine ⟨o, ho, ?_⟩
    rw [hr]
    rcases he with rfl | rfl <;> simp

theorem ds_reach_mono {L₁ L₂ : List Op} (hm : ∀ e ∈ edges L₁, e ∈ edges L₂) {x y : Anchor}
    (r : Reach L₁ x y) : Reach L₂ x y := by
  induction r with
  | edge he => exact .edge (hm _ he)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem ds_reach_mono_ops {L₁ L₂ : List Op} (hm : ∀ o ∈ L₁, o ∈ L₂) {x y : Anchor}
    (r : Reach L₁ x y) : Reach L₂ x y := by
  refine ds_reach_mono (fun e he => ?_) r
  obtain ⟨o, ho, u, v, hr, he⟩ := ds_mem_edges.1 he
  exact ds_mem_edges.2 ⟨o, hm o ho, u, v, hr, he⟩

theorem ds_reach_src {L : List Op} {x y : Anchor} (r : Reach L x y) : ∃ e ∈ edges L, e.src = x := by
  induction r with
  | edge he => exact ⟨_, he, rfl⟩
  | trans _ _ ih₁ _ => exact ih₁

theorem ds_reach_dst {L : List Op} {x y : Anchor} (r : Reach L x y) : ∃ e ∈ edges L, e.dst = y := by
  induction r with
  | edge he => exact ⟨_, he, rfl⟩
  | trans _ _ _ ih₂ => exact ih₂

/-- The endpoints of an edge of a history are its lines (or the sentinels). -/
theorem ds_edge_atom {K : List Op} (h : Hist K) {e : Edge} (he : e ∈ edges K) {z : OpId}
    (hz : e.src = .atom z ∨ e.dst = .atom z) : ∃ q ∈ K, q.id = z := by
  obtain ⟨o, ho, u, v, hr, he⟩ := ds_mem_edges.1 he
  have anch : ∀ y, (u = .atom y ∨ v = .atom y) → ∃ q ∈ K, q.id = y := by
    intro y hy
    obtain ⟨p, hp, hid, -⟩ := Proof.mem_inserted.1 (Proof.ins_saw_ctx h o ho u v hr y hy).2
    exact ⟨p, hp, hid⟩
  rcases he with rfl | rfl
  · rcases hz with hz | hz
    · exact anch z (.inl hz)
    · simp only [Anchor.atom.injEq] at hz; exact ⟨o, ho, hz⟩
  · rcases hz with hz | hz
    · simp only [Anchor.atom.injEq] at hz; exact ⟨o, ho, hz⟩
    · exact anch z (.inr hz)

theorem ds_dst_inserted {K : List Op} (h : Hist K) {e : Edge} (he : e ∈ edges K) {z : OpId}
    (hz : e.dst = .atom z) : z ∈ inserted K := by
  obtain ⟨o, ho, u, v, hr, he⟩ := ds_mem_edges.1 he
  rcases he with rfl | rfl
  · simp only [Anchor.atom.injEq] at hz
    exact Proof.mem_inserted.2 ⟨o, ho, hz, u, v, hr⟩
  · exact (Proof.ins_saw_ctx h o ho u v hr z (.inr hz)).2

theorem ds_stop_getElem : ∀ (l : List Anchor) (i : Nat), .stop ∉ l →
    (l ++ [.stop])[i]? = some .stop → (l ++ [.stop])[i + 1]? = none
  | [], i, _, h => by cases i <;> simp_all
  | a :: l, i, hn, h => by
    cases i with
    | zero =>
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h
      exact absurd (h ▸ List.mem_cons_self ..) hn
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ] at h ⊢
      exact ds_stop_getElem l k (fun h' => hn (List.mem_cons_of_mem _ h')) h

/-- Insert anchors are never `stop` above or `start` below. -/
theorem ds_anchors {P : List Op} (h : Hist P) : ∀ o ∈ P, ∀ u v, o.raw = .ins u v →
    u ≠ .stop ∧ v ≠ .start := by
  induction h with
  | nil => intro o ho; cases ho
  | @snoc ops o d _ _ _ _ _ hv ih =>
    intro c hc u v hr
    rcases List.mem_append.1 hc with hc | hc
    · exact ih c hc u v hr
    · rw [List.mem_singleton.1 hc] at hr
      unfold ValidOn at hv
      rw [hr] at hv
      obtain ⟨i, hu, hv⟩ := hv
      constructor
      · rintro rfl
        have e : full d = (Anchor.start :: d.map .atom) ++ [.stop] := by simp [full]
        rw [e] at hu hv
        rw [ds_stop_getElem _ i (by simp) hu] at hv
        cases hv
      · rintro rfl
        unfold full at hv
        simp only [List.cons_append, List.getElem?_cons_succ] at hv
        have := List.mem_of_getElem? hv
        simp at this

/-- Adjacent lines of a document are ordered by any relation it is sorted by. -/
theorem ds_adj_rest {R : OpId → OpId → Prop} {x w : OpId} : ∀ (d : List OpId) (k : Nat), d.Pairwise R →
    (d.map .atom ++ [Anchor.stop])[k]? = some (.atom x) →
    (d.map .atom ++ [Anchor.stop])[k + 1]? = some (.atom w) → R x w
  | [], k, _, h₁, _ => by cases k <;> simp at h₁
  | y :: d, k, hp, h₁, h₂ => by
    rw [List.pairwise_cons] at hp
    cases k with
    | zero =>
      simp only [List.map_cons, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
        Anchor.atom.injEq, List.getElem?_cons_succ] at h₁ h₂
      subst h₁
      cases d with
      | nil => simp at h₂
      | cons z d =>
        simp only [List.map_cons, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
          Anchor.atom.injEq] at h₂
        subst h₂
        exact hp.1 _ (List.mem_cons_self ..)
    | succ k =>
      simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ] at h₁ h₂
      exact ds_adj_rest d k hp.2 h₁ h₂

theorem ds_adj_reach {ops : List Op} {d : Doc} (hg : GraggleDenotes ops d) {i : Nat} {x w : OpId}
    (h₁ : (full d)[i]? = some (.atom x)) (h₂ : (full d)[i + 1]? = some (.atom w)) :
    Reach ops (.atom x) (.atom w) := by
  unfold full at h₁ h₂
  cases i with
  | zero => simp at h₁
  | succ k =>
    simp only [List.cons_append, List.getElem?_cons_succ] at h₁ h₂
    exact ds_adj_rest d k hg.2.2.2.1 h₁ h₂

/-- Adding one insert `o` whose line no earlier edge mentions. -/
theorem ds_reach_snoc {L : List Op} {o : Op} {u v : Anchor} (hr : o.raw = .ins u v)
    (hsrc : ∀ e ∈ edges L, e.src ≠ .atom o.id) (hdst : ∀ e ∈ edges L, e.dst ≠ .atom o.id)
    {x z : Anchor} (h : Reach (L ++ [o]) x z) :
    Reach L x z ∨ ((x = u ∨ Reach L x u ∨ x = .atom o.id) ∧ (z = .atom o.id ∨ z = v ∨ Reach L v z)) := by
  induction h with
  | @edge e he =>
    unfold edges at he
    rw [List.flatMap_append, List.mem_append] at he
    rcases he with he | he
    · exact .inl (.edge he)
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hr, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact .inr ⟨.inl rfl, .inl rfl⟩
      · exact .inr ⟨.inr (.inr rfl), .inr (.inl rfl)⟩
  | @trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | ⟨p₁, q₁⟩ <;> rcases ih₂ with h₂ | ⟨p₂, q₂⟩
    · exact .inl (.trans h₁ h₂)
    · refine .inr ⟨?_, q₂⟩
      rcases p₂ with rfl | p₂ | rfl
      · exact .inr (.inl h₁)
      · exact .inr (.inl (.trans h₁ p₂))
      · obtain ⟨e, he, hd⟩ := ds_reach_dst h₁; exact absurd hd (hdst e he)
    · refine .inr ⟨p₁, ?_⟩
      rcases q₁ with rfl | rfl | q₁
      · obtain ⟨e, he, hs⟩ := ds_reach_src h₂; exact absurd hs (hsrc e he)
      · exact .inr (.inr h₂)
      · exact .inr (.inr (.trans q₁ h₂))
    · exact .inr ⟨p₁, q₂⟩

theorem ds_inj_id : ∀ {H : List Op}, (H.map (·.id)).Nodup → ∀ {p q : Op}, p ∈ H → q ∈ H → p.id = q.id → p = q
  | [], _, _, _, hp, _, _ => by cases hp
  | r :: H, hn, p, q, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with h1 | hp' <;> rcases List.mem_cons.1 hq with h2 | hq'
    · rw [h1, h2]
    · exact absurd (by rw [← h1, he]; exact List.mem_map_of_mem (f := (·.id)) hq') hn.1
    · exact absurd (by rw [← h2, ← he]; exact List.mem_map_of_mem (f := (·.id)) hp') hn.1
    · exact ds_inj_id hn.2 hp' hq' he

/-! ## The key lemma: what `H` orders between `a` and `b` lies in the span

Adding the ops of `H` one at a time to `S`, an unseen insert `c` between `u`
and `v` could only put `c` between `a` and `b` if `a ⇝ u` and `v ⇝ b` already;
its author saw `u` before `v`, so `u` was already between `a` and `b`, hence
in the span, and the insert anchors on the span: excluded. -/

theorem ds_inv {H S : List Op} {X : List OpId} {a b : OpId} (hH : Hist H) (hS : Hist S)
    (hsub : ∀ o ∈ S, o ∈ H)
    (hU : ∀ o ∈ H, o ∉ S → ∀ y, InSpan S X y → y ∉ opAtoms o)
    (ha : X.head? = some a) (hb : X.getLast? = some b) :
    ∀ {P : List Op}, Hist P → (∀ o ∈ P, o ∈ H) → ∀ y,
      Reach (S ++ P) (.atom a) (.atom y) → Reach (S ++ P) (.atom y) (.atom b) → InSpan S X y := by
  have haX : InSpan S X a := .inl (List.mem_of_mem_head? ha)
  have hbX : InSpan S X b := .inl (List.mem_of_getLast? hb)
  have hids := (Proof.hist_basic hH).1
  have hnoStart : ∀ L : List Op, (∀ o ∈ L, o ∈ H) → ∀ x, ¬ Reach L x .start := by
    intro L hL x r
    obtain ⟨e, he, hd⟩ := ds_reach_dst r
    obtain ⟨o, ho, u, v, hr, rfl | rfl⟩ := ds_mem_edges.1 he
    · cases hd
    · exact (ds_anchors hH o (hL o ho) u v hr).2 hd
  have hnoStop : ∀ L : List Op, (∀ o ∈ L, o ∈ H) → ∀ x, ¬ Reach L .stop x := by
    intro L hL x r
    obtain ⟨e, he, hs⟩ := ds_reach_src r
    obtain ⟨o, ho, u, v, hr, rfl | rfl⟩ := ds_mem_edges.1 he
    · exact (ds_anchors hH o (hL o ho) u v hr).1 hs
    · cases hs
  intro P hP
  induction hP with
  | nil =>
    intro _ y h₁ h₂
    rw [List.append_nil] at h₁ h₂
    obtain ⟨e, he, hd⟩ := ds_reach_dst h₁
    exact .inr ⟨ds_dst_inserted hS he hd, a, b, ha, hb, h₁, h₂⟩
  | @snoc P' o d hP' hfresh _ hcl hspec hvalid ih =>
    intro hPH
    have hP'H : ∀ q ∈ P', q ∈ H := fun q hq => hPH q (List.mem_append_left _ hq)
    have hoH : o ∈ H := hPH o (List.mem_append_right _ (List.mem_singleton_self _))
    have IH := ih hP'H
    have hLH : ∀ q ∈ S ++ P', q ∈ H := fun q hq => (List.mem_append.1 hq).elim (hsub q) (hP'H q)
    rw [← List.append_assoc]
    by_cases hoS : o ∈ S
    · intro y h₁ h₂
      have hm : ∀ q ∈ S ++ P' ++ [o], q ∈ S ++ P' := fun q hq => by
        rcases List.mem_append.1 hq with hq | hq
        · exact hq
        · rw [List.mem_singleton.1 hq]; exact List.mem_append_left _ hoS
      exact IH y (ds_reach_mono_ops hm h₁) (ds_reach_mono_ops hm h₂)
    · cases hr : o.raw with
      | del z =>
        intro y h₁ h₂
        have hm : ∀ e ∈ edges (S ++ P' ++ [o]), e ∈ edges (S ++ P') := fun e he => by
          obtain ⟨q, hq, u, v, hqr, he⟩ := ds_mem_edges.1 he
          rcases List.mem_append.1 hq with hq | hq
          · exact ds_mem_edges.2 ⟨q, hq, u, v, hqr, he⟩
          · rw [List.mem_singleton.1 hq, hr] at hqr; cases hqr
        exact IH y (ds_reach_mono hm h₁) (ds_reach_mono hm h₂)
      | ins u v =>
        have hat := hU o hoH hoS
        have hcat : o.id ∈ opAtoms o := by simp [opAtoms, hr]
        have huat : ∀ x, u = .atom x → x ∈ opAtoms o := by
          intro x hx; simp [opAtoms, hr, hx, anchorAtoms]
        have hvat : ∀ x, v = .atom x → x ∈ opAtoms o := by
          intro x hx; simp [opAtoms, hr, hx, anchorAtoms]
        have key : ∀ e ∈ edges (S ++ P'), ∀ z, (e.src = .atom z ∨ e.dst = .atom z) → z ≠ o.id := by
          intro e he z hz hzo
          unfold edges at he
          rw [List.flatMap_append, List.mem_append] at he
          rcases he with he | he
          · obtain ⟨q, hq, hqz⟩ := ds_edge_atom hS he hz
            have : q = o := ds_inj_id hids (hsub q hq) hoH (hqz.trans hzo)
            exact hoS (this ▸ hq)
          · obtain ⟨q, hq, hqz⟩ := ds_edge_atom hP' he hz
            exact hfresh (by rw [← hzo, ← hqz]; exact List.mem_map_of_mem (f := (·.id)) hq)
        have fsrc : ∀ e ∈ edges (S ++ P'), e.src ≠ .atom o.id := fun e he h => key e he _ (.inl h) rfl
        have fdst : ∀ e ∈ edges (S ++ P'), e.dst ≠ .atom o.id := fun e he h => key e he _ (.inr h) rfl
        have hao : (Anchor.atom a) ≠ .atom o.id := fun h => hat a haX (by cases h; exact hcat)
        have hbo : (Anchor.atom b) ≠ .atom o.id := fun h => hat b hbX (by cases h; exact hcat)
        have hua : u ≠ .atom a := fun h => hat a haX (huat a h)
        have hvb : v ≠ .atom b := fun h => hat b hbX (hvat b h)
        have Z : Reach (S ++ P') (.atom a) u → Reach (S ++ P') v (.atom b) → False := by
          intro r₁ r₂
          have anc := ds_anchors hH o hoH u v hr
          cases u with
          | start => exact hnoStart _ hLH _ r₁
          | stop => exact anc.1 rfl
          | atom x =>
            cases v with
            | start => exact anc.2 rfl
            | stop => exact hnoStop _ hLH _ r₂
            | atom w =>
              have hview : Hist (P'.filter fun p => o.past.contains p.id) :=
                hist_sub hP' List.filter_sublist (fun q hq p hp hpq => by
                  have hq' := List.mem_filter.1 hq
                  refine List.mem_filter.2 ⟨hp, List.contains_iff_mem.2 ?_⟩
                  exact hcl q hq'.1 (List.contains_iff_mem.1 hq'.2) _ hpq)
              have hg := (graggle_iff_spec hview d).2 hspec
              unfold ValidOn at hvalid
              rw [hr] at hvalid
              obtain ⟨i, h₁, h₂⟩ := hvalid
              have rv := ds_adj_reach hg h₁ h₂
              have rL : Reach (S ++ P') (.atom x) (.atom w) :=
                ds_reach_mono_ops (fun q hq => List.mem_append_right _ (List.mem_filter.1 hq).1) rv
              exact hat x (IH x r₁ (.trans rL r₂)) (huat x rfl)
        intro y h₁ h₂
        rcases ds_reach_snoc hr fsrc fdst h₁ with h₁ | ⟨p₁, q₁⟩ <;>
          rcases ds_reach_snoc hr fsrc fdst h₂ with h₂ | ⟨p₂, q₂⟩
        · exact IH y h₁ h₂
        · exfalso
          refine Z ?_ ?_
          · rcases p₂ with p₂ | p₂ | p₂
            · rw [← p₂]; exact h₁
            · exact .trans h₁ p₂
            · rw [p₂] at h₁; obtain ⟨e, he, hd⟩ := ds_reach_dst h₁; exact absurd hd (fdst e he)
          · rcases q₂ with q₂ | q₂ | q₂
            · exact absurd q₂ hbo
            · exact absurd q₂.symm hvb
            · exact q₂
        · exfalso
          refine Z ?_ ?_
          · rcases p₁ with p₁ | p₁ | p₁
            · exact absurd p₁.symm hua
            · exact p₁
            · exact absurd p₁ hao
          · rcases q₁ with q₁ | q₁ | q₁
            · rw [q₁] at h₂; obtain ⟨e, he, hs⟩ := ds_reach_src h₂; exact absurd hs (fsrc e he)
            · rw [← q₁]; exact h₂
            · exact .trans q₁ h₂
        · exfalso
          refine Z ?_ ?_
          · rcases p₁ with p₁ | p₁ | p₁
            · exact absurd p₁.symm hua
            · exact p₁
            · exact absurd p₁ hao
          · rcases q₂ with q₂ | q₂ | q₂
            · exact absurd q₂ hbo
            · exact absurd q₂.symm hvb
            · exact q₂

/-! ## Liveness -/

theorem ds_dead_mono {S H : List Op} (hsub : ∀ o ∈ S, o ∈ H) {e : Edge} (h : e.dead S = true) :
    e.dead H = true := by
  unfold Edge.dead at *
  cases hd : e.dst with
  | atom x =>
    rw [hd] at h; simp only at h ⊢
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 h
    exact List.any_eq_true.2 ⟨q, hsub q hq, hq'⟩
  | start => rw [hd] at h; cases h
  | stop => rw [hd] at h; cases h

theorem ds_dead_H {S H : List Op} {e : Edge} {x : OpId} (hd : e.dst = .atom x) (hS : e.dead S = false)
    (hno : ∀ q ∈ H, q ∉ S → x ∉ opAtoms q) : e.dead H = false := by
  unfold Edge.dead at *
  rw [hd] at hS ⊢
  simp only at hS ⊢
  rw [List.any_eq_false] at hS ⊢
  intro q hq h
  by_cases hqS : q ∈ S
  · exact hS q hqS h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hno q hq hqS (by simp [opAtoms, h.1])

/-- A line of `S` that no unseen op deletes or anchors an edge into stays alive. -/
theorem ds_alive_H {S H : List Op} (hsub : ∀ o ∈ S, o ∈ H) {x : OpId} (hx : alive S x = true)
    (hno : ∀ q ∈ H, q ∉ S → x ∉ opAtoms q) : alive H x = true := by
  unfold alive incoming at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, beq_iff_eq,
    Bool.not_eq_true'] at hx ⊢
  refine ⟨?_, fun e ⟨he, hd⟩ => ?_⟩
  · obtain ⟨o, ho, hid, hi⟩ := Proof.mem_inserted.1 hx.1
    exact Proof.mem_inserted.2 ⟨o, hsub o ho, hid, hi⟩
  · obtain ⟨o, ho, u, v, hr, he'⟩ := ds_mem_edges.1 he
    by_cases hoS : o ∈ S
    · have heS : e ∈ edges S := ds_mem_edges.2 ⟨o, hoS, u, v, hr, he'⟩
      exact ds_dead_H hd (hx.2 e ⟨heS, hd⟩) hno
    · exfalso
      apply hno o ho hoS
      rcases he' with rfl | rfl
      · simp only [Anchor.atom.injEq] at hd; simp [opAtoms, hr, hd]
      · simp only at hd; simp [opAtoms, hr, hd, anchorAtoms]

theorem ds_alive_S {S H : List Op} (hsub : ∀ o ∈ S, o ∈ H) {x : OpId} (hx : alive H x = true)
    (hi : x ∈ inserted S) : alive S x = true := by
  unfold alive incoming at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, beq_iff_eq,
    Bool.not_eq_true'] at hx ⊢
  refine ⟨hi, fun e ⟨he, hd⟩ => ?_⟩
  have heH : e ∈ edges H := by
    obtain ⟨o, ho, u, v, hr, he'⟩ := ds_mem_edges.1 he
    exact ds_mem_edges.2 ⟨o, hsub o ho, u, v, hr, he'⟩
  have hH := hx.2 e ⟨heH, hd⟩
  cases h : e.dead S
  · rfl
  · rw [ds_dead_mono hsub h] at hH; cases hH

/-! ## Positions in a sorted list -/

theorem ds_between {α} {R : α → α → Prop} (ht : ∀ x y z, R x y → R y z → R x z) {l p r s : List α} {a b : α}
    (hl : l = p ++ a :: (r ++ b :: s)) (hp : l.Pairwise R) (hirr : ∀ x ∈ l, ¬ R x x) :
    ∀ x ∈ l, R a x → R x b → x ∈ r := by
  intro x hx h₁ h₂
  subst hl
  have hp1 := List.pairwise_append.1 hp
  have hbs : ∀ y ∈ s, R b y :=
    (List.pairwise_cons.1 (List.pairwise_append.1 (List.pairwise_cons.1 hp1.2.1).2).2.1).1
  rcases List.mem_append.1 hx with hx' | hx'
  · exact absurd (ht _ _ _ (hp1.2.2 x hx' a (List.mem_cons_self ..)) h₁) (hirr x hx)
  rcases List.mem_cons.1 hx' with rfl | hx'
  · exact absurd h₁ (hirr x hx)
  rcases List.mem_append.1 hx' with hx' | hx'
  · exact hx'
  rcases List.mem_cons.1 hx' with rfl | hx'
  · exact absurd h₂ (hirr x hx)
  · exact absurd (ht _ _ _ h₂ (hbs x hx')) (hirr x hx)

theorem ds_inner {α} {R : α → α → Prop} (ht : ∀ x y z, R x y → R y z → R x z) {A X B : List α} {a b : α}
    (hp : (A ++ X ++ B).Pairwise R) (hirr : ∀ x ∈ A ++ X ++ B, ¬ R x x) (ha : a ∈ X) (hb : b ∈ X) :
    ∀ x ∈ A ++ X ++ B, R a x → R x b → x ∈ X := by
  intro x hx h₁ h₂
  rw [List.pairwise_append, List.pairwise_append] at hp
  rcases List.mem_append.1 hx with hx' | hx'
  · rcases List.mem_append.1 hx' with hx' | hx'
    · exact absurd (ht _ _ _ (hp.1.2.2 x hx' a ha) h₁) (hirr x hx)
    · exact hx'
  · exact absurd (ht _ _ _ h₂ (hp.2.2 b (List.mem_append_right _ hb) x hx')) (hirr x hx)

/-! ## `DeclS1Span` -/

theorem declS1Span : DeclS1Span := by
  intro H S d d' X hH hsub hdc hSd hHd hX ⟨i, hXi⟩ hU
  have hsubm : ∀ o ∈ S, o ∈ H := fun o ho => hsub.subset ho
  have hS := hist_sub hH hsub hdc
  have GS := (graggle_iff_spec hS d).2 hSd
  have GH := (graggle_iff_spec hH d').2 hHd
  obtain ⟨a, ha⟩ : ∃ a, X.head? = some a := by
    cases X with
    | nil => exact absurd rfl hX
    | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, X.getLast? = some b := by
    cases h : X.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hX
    | some b => exact ⟨b, rfl⟩
  have hXsub : X.Sublist d := by
    have h := (List.take_sublist X.length (d.drop i)).trans (List.drop_sublist i d)
    rwa [← hXi] at h
  have hXd : d = d.take i ++ X ++ (d.drop i).drop X.length := by
    calc d = d.take i ++ d.drop i := (List.take_append_drop i d).symm
      _ = d.take i ++ ((d.drop i).take X.length ++ (d.drop i).drop X.length) := by
          rw [List.take_append_drop X.length]
      _ = _ := by rw [← hXi, List.append_assoc]
  have SH : ∀ {x y : Anchor}, Reach S x y → Reach H x y := fun r => ds_reach_mono_ops hsubm r
  have aliveX : ∀ x ∈ X, x ∈ d' := fun x hx =>
    (GH.2.1 x).2 (ds_alive_H hsubm ((GS.2.1 x).1 (hXsub.subset hx))
      (fun q hq hqS => hU q hq hqS x (.inl hx)))
  have L1 : ∀ y, Reach H (.atom a) (.atom y) → Reach H (.atom y) (.atom b) → InSpan S X y :=
    fun y h₁ h₂ => ds_inv hH hS hsubm hU ha hb hH (fun _ h => h) y
      (ds_reach_mono_ops (fun _ h => List.mem_append_right S h) h₁)
      (ds_reach_mono_ops (fun _ h => List.mem_append_right S h) h₂)
  have irrH : ∀ x ∈ d', ¬ Reach H (.atom x) (.atom x) := fun x hx => GH.2.2.2.2 x ((GH.2.1 x).1 hx)
  have irrS : ∀ x ∈ d, ¬ Reach S (.atom x) (.atom x) := fun x hx => GS.2.2.2.2 x ((GS.2.1 x).1 hx)
  have hXS : X.Pairwise (fun x y => Reach S (.atom x) (.atom y)) := GS.2.2.2.1.sublist hXsub
  obtain ⟨X', hX'⟩ := List.head?_eq_some_iff.1 ha
  obtain ⟨X'', hX''⟩ := List.getLast?_eq_some_iff.1 hb
  have inner : ∀ x ∈ X, x ≠ a → x ≠ b → Reach S (.atom a) (.atom x) ∧ Reach S (.atom x) (.atom b) := by
    intro x hx hxa hxb
    constructor
    · have h := hXS; rw [hX'] at h hx
      exact (List.pairwise_cons.1 h).1 x ((List.mem_cons.1 hx).resolve_left hxa)
    · have h := hXS; rw [hX''] at h hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (List.pairwise_append.1 h).2.2 x hx b (List.mem_singleton_self _)
      · exact absurd (List.mem_singleton.1 hx) hxb
  obtain ⟨p, q, hd'⟩ := List.append_of_mem (aliveX a (List.mem_of_mem_head? ha))
  cases hXc : X' with
  | nil =>
    rw [hXc] at hX'
    subst hX'
    refine ⟨i, hXi, p.length, ?_⟩
    rw [hd']; simp
  | cons z zs =>
    rw [hXc] at hX'
    have hbX' : b ∈ X' := by
      rw [hX'] at hb
      rw [List.getLast?_cons_cons] at hb
      rw [hXc]; exact List.mem_of_getLast? hb
    have hab : Reach S (.atom a) (.atom b) := by
      have h := hXS; rw [hX'] at h
      exact (List.pairwise_cons.1 h).1 b (hXc ▸ hbX')
    have hbd' : b ∈ d' := aliveX b (List.mem_of_getLast? hb)
    have hbq : b ∈ q := by
      have hpw := GH.2.2.2.1; rw [hd'] at hpw hbd'
      rcases List.mem_append.1 hbd' with hbp | hbq
      · exact absurd (Reach.trans ((List.pairwise_append.1 hpw).2.2 b hbp a (List.mem_cons_self ..))
          (SH hab)) (irrH b (aliveX b (List.mem_of_getLast? hb)))
      · rcases List.mem_cons.1 hbq with rfl | hbq
        · exact absurd hab (irrS b (hXsub.subset (List.mem_of_getLast? hb)))
        · exact hbq
    obtain ⟨r, s, hq⟩ := List.append_of_mem hbq
    have hd2 : d' = p ++ a :: (r ++ b :: s) := by rw [hd', hq]
    have between := ds_between (R := fun x y => Reach H (.atom x) (.atom y))
      (fun _ _ _ => Reach.trans) hd2 GH.2.2.2.1 irrH
    have hYsub : (a :: (r ++ [b])).Sublist d' := by
      rw [hd2]
      exact ((List.Sublist.refl r).append ((List.nil_sublist s).cons_cons b)).cons_cons a
        |>.trans (List.sublist_append_right p _)
    have hXY : X = a :: (r ++ [b]) := by
      refine eq_of_pairwise (R := fun x y => Reach H (.atom x) (.atom y))
        (GS.2.2.1.sublist hXsub) (GH.2.2.1.sublist hYsub) (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
        (hXS.imp SH) ?_
      · by_cases hxa : x = a
        · rw [hxa]; exact List.mem_cons_self ..
        by_cases hxb : x = b
        · rw [hxb]; simp
        obtain ⟨r₁, r₂⟩ := inner x hx hxa hxb
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (between x (aliveX x hx) (SH r₁) (SH r₂)))
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_of_mem_head? ha
        rcases List.mem_append.1 hx with hx | hx
        case inr => rw [List.mem_singleton.1 hx]; exact List.mem_of_getLast? hb
        have hpw := GH.2.2.2.1
        have r₁ : Reach H (.atom a) (.atom x) := by
          have h := hpw.sublist (by rw [hd2]; exact Proof.pair_of_right (List.mem_append_left _ hx))
          exact (List.pairwise_pair (R := fun u w => Reach H (.atom u) (.atom w))).1 h
        have r₂ : Reach H (.atom x) (.atom b) := by
          have e : d' = (p ++ a :: r) ++ b :: s := by rw [hd2]; simp
          have h := hpw.sublist (by rw [e]; exact Proof.pair_of_left (y := x) (by simp [hx]))
          exact (List.pairwise_pair (R := fun u w => Reach H (.atom u) (.atom w))).1 h
        have hxd' : x ∈ d' := by rw [hd2]; simp [hx]
        rcases L1 x r₁ r₂ with hxX | ⟨hins, a', b', ha', hb', s₁, s₂⟩
        · exact hxX
        · rw [ha] at ha'; rw [hb] at hb'
          cases ha'; cases hb'
          have hxd : x ∈ d := (GS.2.1 x).2 (ds_alive_S hsubm ((GH.2.1 x).1 hxd') hins)
          have hpS := GS.2.2.2.1; rw [hXd] at hpS
          have hirr : ∀ y ∈ d.take i ++ X ++ (d.drop i).drop X.length, ¬ Reach S (.atom y) (.atom y) := by
            intro y hy; rw [← hXd] at hy; exact irrS y hy
          exact ds_inner (R := fun x y => Reach S (.atom x) (.atom y)) (fun _ _ _ => Reach.trans) hpS hirr
            (List.mem_of_mem_head? ha) (List.mem_of_getLast? hb) x (by rw [← hXd]; exact hxd) s₁ s₂
      · refine (GH.2.2.2.1.sublist hYsub).imp_of_mem ?_
        intro x y hx _ hxy hyx
        exact irrH x (hYsub.subset hx) (.trans hxy hyx)
    refine ⟨i, hXi, p.length, ?_⟩
    rw [hXY, hd2]
    simp only [List.drop_left', List.length_cons, List.length_append, List.take_succ_cons]
    simp [List.take_append, List.take_of_length_le (Nat.le_succ r.length)]

/-! ## What `land` computes covers the hypothesis

`land` reads a declaration's span as `spanIn` of the serial order that
`placeRun` gives the past's ops (`Cli.spanOf`). Every graggle edge goes
forward in that order (`placeRun_hist`), so whatever the graggle orders
between the declaration's ends lies between them there too. -/

theorem ds_idx_cons_ne {α} [DecidableEq α] {c z : α} (l : List α) (h : c ≠ z) :
    (c :: l).idxOf z = l.idxOf z + 1 := by
  rw [List.idxOf_cons]; simp [h]

theorem ds_idx_lt {α} [DecidableEq α] {x y : α} : ∀ {l : List α}, l.Nodup → [x, y].Sublist l →
    l.idxOf x < l.idxOf y
  | [], _, h => by cases h
  | c :: l, hn, h => by
    have hc := (List.nodup_cons.1 hn)
    cases h with
    | cons _ h =>
      have hx : c ≠ x := fun e => hc.1 (e ▸ h.subset (List.mem_cons_self ..))
      have hy : c ≠ y := fun e => hc.1 (e ▸ h.subset (by simp))
      rw [ds_idx_cons_ne _ hx, ds_idx_cons_ne _ hy]
      exact Nat.succ_lt_succ (ds_idx_lt hc.2 h)
    | cons_cons _ h =>
      have hy : y ∈ l := h.subset (List.mem_singleton_self _)
      have hxy : x ≠ y := fun e => hc.1 (e ▸ hy)
      rw [List.idxOf_cons_self, ds_idx_cons_ne _ hxy]
      exact Nat.zero_lt_succ _

theorem ds_idx_map : ∀ (l : List OpId) (z : OpId), (l.map Anchor.atom).idxOf (.atom z) = l.idxOf z
  | [], _ => rfl
  | c :: l, z => by
    by_cases h : c = z
    · subst h; simp [List.idxOf_cons_self]
    · rw [List.map_cons, ds_idx_cons_ne _ (by simpa using h), ds_idx_cons_ne _ h, ds_idx_map l z]

/-- Graggle reachability between lines of a history is order in `placeRun`'s list. -/
theorem ds_reach_ids {S : List Op} (h : Hist S) {st : Lines.State}
    (hst : LinesS.placeRun S [] = some st) {x y : OpId} (r : Reach S (.atom x) (.atom y)) :
    x ∈ st.ids ∧ y ∈ st.ids ∧ st.ids.idxOf x < st.ids.idxOf y := by
  obtain ⟨st', h1, hnd, hids, hfw⟩ := LinesS.placeRun_hist h
  rw [hst] at h1; cases h1
  have key : ∀ {u w : Anchor}, Reach S u w → u ∈ st.full ∧ w ∈ st.full ∧ st.full.idxOf u < st.full.idxOf w := by
    intro u w r
    induction r with
    | edge he =>
      have hs := hfw _ he
      exact ⟨hs.subset (List.mem_cons_self ..), hs.subset (by simp), ds_idx_lt hnd hs⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, Nat.lt_trans ih₁.2.2 ih₂.2.2⟩
  obtain ⟨hx, hy, hlt⟩ := key r
  have e : st.full = Anchor.start :: (st.ids.map Anchor.atom ++ [.stop]) := by simp [Lines.State.full]
  have mem : ∀ z, Anchor.atom z ∈ st.full → z ∈ st.ids := by intro z hz; rw [e] at hz; simpa using hz
  have idx : ∀ z, z ∈ st.ids → st.full.idxOf (.atom z) = st.ids.idxOf z + 1 := by
    intro z hz
    rw [e, ds_idx_cons_ne _ (by simp), List.idxOf_append, if_pos (by simpa using hz), ds_idx_map]
  have hx' := mem x hx; have hy' := mem y hy
  rw [idx x hx', idx y hy'] at hlt
  exact ⟨hx', hy', by omega⟩

theorem ds_head_le {l : List Nat} {i m : Nat} (hp : l.Pairwise (· < ·)) (hh : l.head? = some i)
    (hm : m ∈ l) : i ≤ m := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
  rcases List.mem_cons.1 hm with rfl | hm
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.1 hp).1 m hm)

theorem ds_le_last {l : List Nat} {j m : Nat} (hp : l.Pairwise (· < ·)) (hl : l.getLast? = some j)
    (hm : m ∈ l) : m ≤ j := by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 hl
  rcases List.mem_append.1 hm with hm | hm
  · exact Nat.le_of_lt ((List.pairwise_append.1 hp).2.2 m hm j (List.mem_singleton_self _))
  · exact Nat.le_of_eq (List.mem_singleton.1 hm)

/-- A line strictly between two of `ids` in the serial list is in `spanIn`. -/
theorem ds_mem_spanIn {st ids : List Nat} {a b y : Nat} (ha : a ∈ ids) (hb : b ∈ ids)
    (haS : a ∈ st) (hbS : b ∈ st) (hyS : y ∈ st)
    (h₁ : st.idxOf a < st.idxOf y) (h₂ : st.idxOf y < st.idxOf b) : y ∈ spanIn st ids := by
  have inpos : ∀ z, z ∈ ids → z ∈ st → st.idxOf z ∈ (List.range st.length).filter
      (fun k => ids.contains (st.getD k 0)) := by
    intro z hz hzs
    have hlt := List.idxOf_lt_length_of_mem hzs
    refine List.mem_filter.2 ⟨List.mem_range.2 hlt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]
    exact List.contains_iff_mem.2 hz
  have hpw : ((List.range st.length).filter (fun k => ids.contains (st.getD k 0))).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  unfold spanIn
  dsimp only
  split
  · next i j hi hj =>
    rw [List.mem_eraseDups]
    refine List.mem_append_right _ ?_
    have hia := ds_head_le hpw hi (inpos a ha haS)
    have hbj := ds_le_last hpw hj (inpos b hb hbS)
    have hyl := List.idxOf_lt_length_of_mem hyS
    have hk : ((st.drop i).take (j + 1 - i))[st.idxOf y - i]? = some y := by
      rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd (by omega) h), List.getElem?_drop,
        show i + (st.idxOf y - i) = st.idxOf y by omega, List.getElem?_eq_getElem hyl,
        List.getElem_idxOf hyl]
    exact List.mem_of_getElem? hk
  · next hn =>
    exfalso
    have hne : ∀ l : List Nat, ∀ m ∈ l, ∃ i j, l.head? = some i ∧ l.getLast? = some j := by
      intro l m hm
      cases l with
      | nil => cases hm
      | cons c t => exact ⟨c, _, rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil c t)⟩
    obtain ⟨i, j, hi, hj⟩ := hne _ _ (inpos a ha haS)
    exact hn i j hi hj

/-- **`land`'s span covers `DeclS1Span`'s.** For a history `S` placed by
`placeRun`, every line of `X`'s span in `S`'s graggle is in `spanIn` of the
placed order. -/
theorem inSpan_spanIn {S : List Op} (h : Hist S) {st : Lines.State}
    (hst : LinesS.placeRun S [] = some st) {X : List OpId} {y : OpId} (hy : InSpan S X y) :
    y ∈ spanIn st.ids X := by
  rcases hy with hy | ⟨_, a, b, ha, hb, r₁, r₂⟩
  · exact subset_spanIn _ _ y hy
  · obtain ⟨haS, hyS, h₁⟩ := ds_reach_ids h hst r₁
    obtain ⟨-, hbS, h₂⟩ := ds_reach_ids h hst r₂
    exact ds_mem_spanIn (List.mem_of_mem_head? ha) (List.mem_of_getLast? hb) haS hbS hyS h₁ h₂

/-- **`DeclS1` with `land`'s span.** If no op outside `S` deletes or anchors
on a line of `spanIn` of `placeRun`'s order of `S`, the declaration is the
same block on a clean `main`. -/
theorem declS1_spanIn (H S : List Op) (d d' : Doc) (X : List OpId) (st : Lines.State)
    (hH : Hist H) (hsub : List.Sublist S H) (hdc : ∀ o ∈ S, ∀ p ∈ H, p.id ∈ o.past → p ∈ S)
    (hst : LinesS.placeRun S [] = some st)
    (hSd : SpecDenotes S d) (hHd : SpecDenotes H d') (hX : X ≠ []) (hXi : ∃ i, X = (d.drop i).take X.length)
    (hU : ∀ o ∈ H, o ∉ S → ∀ y ∈ spanIn st.ids X, y ∉ opAtoms o) : SameBlock d d' X :=
  declS1Span H S d d' X hH hsub hdc hSd hHd hX hXi fun o ho hoS y hy =>
    hU o ho hoS y (inSpan_spanIn (hist_sub hH hsub hdc) hst hy)

/-! ## `spanSafe`: what `land` reads, whatever the order of the ops -/

/-- `InSpan` depends only on which ops `S` holds. -/
theorem inSpan_congr {S S' : List Op} (h : ∀ o, o ∈ S ↔ o ∈ S') {X : List OpId} {y : OpId}
    (hy : InSpan S X y) : InSpan S' X y := by
  rcases hy with hy | ⟨hi, a, b, ha, hb, r₁, r₂⟩
  · exact .inl hy
  · refine .inr ⟨?_, a, b, ha, hb, ds_reach_mono_ops (fun o ho => (h o).1 ho) r₁,
      ds_reach_mono_ops (fun o ho => (h o).1 ho) r₂⟩
    obtain ⟨o, ho, hid, hr⟩ := Proof.mem_inserted.1 hi
    exact Proof.mem_inserted.2 ⟨o, (h o).1 ho, hid, hr⟩

theorem ds_reach_fwd {ops : List Op} {st : List Nat} (h : fwdOK ops st = true) {u w : Anchor}
    (r : Reach ops u w) :
    u ∈ (Anchor.start :: (st.map .atom ++ [.stop])) ∧ w ∈ (Anchor.start :: (st.map .atom ++ [.stop])) ∧
      (Anchor.start :: (st.map .atom ++ [.stop])).idxOf u <
        (Anchor.start :: (st.map .atom ++ [.stop])).idxOf w := by
  unfold fwdOK at h
  rw [List.all_eq_true] at h
  induction r with
  | edge he =>
    have := h _ he
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, Nat.lt_trans ih₁.2.2 ih₂.2.2⟩

theorem ds_full_idx {st : List Nat} {z : OpId}
    (hz : Anchor.atom z ∈ (Anchor.start :: (st.map .atom ++ [Anchor.stop]))) :
    z ∈ st ∧ (Anchor.start :: (st.map .atom ++ [Anchor.stop])).idxOf (.atom z) = st.idxOf z + 1 := by
  have hz' : z ∈ st := by simpa using hz
  refine ⟨hz', ?_⟩
  rw [ds_idx_cons_ne _ (by simp), List.idxOf_append, if_pos (by simpa using hz'), ds_idx_map]

/-- **`land`'s span covers `DeclS1Span`'s**, for any `S` holding the same ops
as the list `land` reads, in any order. -/
theorem spanSafe_covers {S ops : List Op} (hm : ∀ o, o ∈ S ↔ o ∈ ops) {X : List OpId} {y : OpId}
    (hy : InSpan S X y) : y ∈ spanSafe ops X := by
  have hy' := inSpan_congr hm hy
  have fallback : y ∈ X ++ inserted ops := by
    rcases hy' with hy | ⟨hi, -⟩
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ hi
  unfold spanSafe
  split
  · next state _ =>
    split
    · next hok =>
      rcases hy' with hy | ⟨_, a, b, ha, hb, r₁, r₂⟩
      · exact subset_spanIn _ _ y hy
      · obtain ⟨ha', hy1, h₁⟩ := ds_reach_fwd hok r₁
        obtain ⟨-, hb', h₂⟩ := ds_reach_fwd hok r₂
        obtain ⟨haS, ea⟩ := ds_full_idx ha'
        obtain ⟨hyS, ey⟩ := ds_full_idx hy1
        obtain ⟨hbS, eb⟩ := ds_full_idx hb'
        rw [ea, ey] at h₁; rw [ey, eb] at h₂
        exact ds_mem_spanIn (List.mem_of_mem_head? ha) (List.mem_of_getLast? hb) haS hbS hyS
          (by omega) (by omega)
    · exact fallback
  · exact fallback

end Mochi.Impl.Agent
