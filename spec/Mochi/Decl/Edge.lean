import Mochi.Impl.Agent.DeclS1

/-!
# C25 P1: tight edges for declaration-level staleness (`DeclS1Edge`)

`docs/proof-plan-c25.md`. `DeclS1Span` (`Impl/Agent/DeclS1.lean`) asks that no
op outside the change's past `S` deletes or anchors on a line of the block's
span. That flags a declaration whenever an edit just above it inserts a line
whose down anchor is the declaration's first line, which is how an edit of the
lemma above usually looks: measured on the 2026-12-09 client, an agent proving
`u` got `decl_stale` because another agent proved `t`, the lemma just above.

`DeclS1Edge` weakens the hypothesis at the two ends. With `a` the block's first
line and `b` its last, an insert whose down anchor is `a` or whose up anchor is
`b` does not count that anchor (`edgeAtoms`). Every delete, every other
anchor and the inserted line itself still count. The conclusion is the same:
the block is the same contiguous block on `main`.

Brute force first: `tools/decl_edge_check.py`, the generator that found the
`DeclS1` counterexample, 8 seeds × 100k histories. The edge rule never fails in
1,323,164 untouched cases, 433,443 of which the span rule rejects. Mutants that
widen the exception (any anchor on either end; the wrong side of each end)
fail 39,529 and 25,350 times.

The proof follows `declS1Span`. The two places that used the hypothesis change:

* `ds_invE` (for `ds_inv`): an unseen insert between `u` and `v` that would put
  its line between `a` and `b` has `u` in the span (as before), so `u` counts
  unless `u = b`. Then its author's view orders `b` before `v`, and `v` is `b`
  or reaches `b`: a cycle through `b`, which is alive on `main`.
* `alive_H_del` (for `ds_alive_H`): a line of `S` that no unseen op deletes
  stays alive. Unseen edges into it are allowed now, and `main` has no zombie,
  so one live incoming edge (its own insert's) makes every incoming edge live.
-/

namespace Mochi.Decl

open Mochi.Lines Mochi.Impl.Agent

/-- The span atoms an op touches, for a block with first line `a` and last line
`b`: as `opAtoms`, except an insert's down anchor `a` or up anchor `b`. -/
def edgeAtoms (a b : OpId) (o : Op) : List OpId :=
  match o.raw with
  | .ins u v => o.id :: ((if u = .atom b then [] else anchorAtoms u) ++
      (if v = .atom a then [] else anchorAtoms v))
  | .del x => [x]

/-- Every atom `edgeAtoms` counts, `opAtoms` counts. -/
theorem edgeAtoms_sub (a b : OpId) (o : Op) : ∀ x ∈ edgeAtoms a b o, x ∈ opAtoms o := by
  intro x hx
  unfold edgeAtoms at hx
  unfold opAtoms
  cases hr : o.raw with
  | del y => rw [hr] at hx; simpa using hx
  | ins u v =>
    rw [hr] at hx
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl hx
    · split at hx
      · cases hx
      · exact .inr (.inl hx)
    · split at hx
      · cases hx
      · exact .inr (.inr hx)

/-- `DeclS1Edge`: as `DeclS1Span`, with `edgeAtoms` for the block's ends. -/
def DeclS1Edge : Prop :=
  ∀ (H S : List Op) (d d' : Doc) (X : List OpId) (a b : OpId), Hist H → List.Sublist S H →
    (∀ o ∈ S, ∀ p ∈ H, p.id ∈ o.past → p ∈ S) →
    SpecDenotes S d → SpecDenotes H d' → X.head? = some a → X.getLast? = some b →
    (∃ i, X = (d.drop i).take X.length) →
    (∀ o ∈ H, o ∉ S → ∀ y, InSpan S X y → y ∉ edgeAtoms a b o) → SameBlock d d' X

/-! ## Lines between the ends stay in the span -/

theorem ds_invE {H S : List Op} {X : List OpId} {a b : OpId} (hH : Hist H) (hS : Hist S)
    (hsub : ∀ o ∈ S, o ∈ H)
    (hU : ∀ o ∈ H, o ∉ S → ∀ y, InSpan S X y → y ∉ edgeAtoms a b o)
    (ha : X.head? = some a) (hb : X.getLast? = some b)
    (hirr : ¬ Reach H (.atom b) (.atom b)) :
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
        have hcat : o.id ∈ edgeAtoms a b o := by simp [edgeAtoms, hr]
        have huat : ∀ x, u = .atom x → x ≠ b → x ∈ edgeAtoms a b o := by
          intro x hx hxb
          have : u ≠ .atom b := by rw [hx]; exact fun h => hxb (Anchor.atom.inj h)
          simp [edgeAtoms, hr, hx, anchorAtoms, hxb]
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
        have Z : (Anchor.atom a = u ∨ Reach (S ++ P') (.atom a) u) →
            (v = .atom b ∨ Reach (S ++ P') v (.atom b)) → False := by
          intro r₁ r₂
          have anc := ds_anchors hH o hoH u v hr
          cases u with
          | start =>
            rcases r₁ with r₁ | r₁
            · cases r₁
            · exact hnoStart _ hLH _ r₁
          | stop => exact anc.1 rfl
          | atom x =>
            cases v with
            | start => exact anc.2 rfl
            | stop =>
              rcases r₂ with r₂ | r₂
              · cases r₂
              · exact hnoStop _ hLH _ r₂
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
              have hxb' : Reach (S ++ P') (.atom x) (.atom b) := by
                rcases r₂ with r₂ | r₂
                · rw [← r₂]; exact rL
                · exact rL.trans r₂
              by_cases hxb : x = b
              · subst hxb
                exact hirr (ds_reach_mono_ops hLH hxb')
              · have hin : InSpan S X x := by
                  rcases r₁ with r₁ | r₁
                  · cases r₁; exact haX
                  · exact IH x r₁ hxb'
                exact hat x hin (huat x rfl hxb)
        intro y h₁ h₂
        rcases ds_reach_snoc hr fsrc fdst h₁ with h₁ | ⟨p₁, q₁⟩ <;>
          rcases ds_reach_snoc hr fsrc fdst h₂ with h₂ | ⟨p₂, q₂⟩
        · exact IH y h₁ h₂
        · exfalso
          refine Z (.inr ?_) ?_
          · rcases p₂ with p₂ | p₂ | p₂
            · rw [← p₂]; exact h₁
            · exact .trans h₁ p₂
            · rw [p₂] at h₁; obtain ⟨e, he, hd⟩ := ds_reach_dst h₁; exact absurd hd (fdst e he)
          · rcases q₂ with q₂ | q₂ | q₂
            · exact absurd q₂ hbo
            · exact .inl q₂.symm
            · exact .inr q₂
        · exfalso
          refine Z ?_ (.inr ?_)
          · rcases p₁ with p₁ | p₁ | p₁
            · exact .inl p₁
            · exact .inr p₁
            · exact absurd p₁ hao
          · rcases q₁ with q₁ | q₁ | q₁
            · rw [q₁] at h₂; obtain ⟨e, he, hs⟩ := ds_reach_src h₂; exact absurd hs (fsrc e he)
            · rw [← q₁]; exact h₂
            · exact .trans q₁ h₂
        · exfalso
          refine Z ?_ ?_
          · rcases p₁ with p₁ | p₁ | p₁
            · exact .inl p₁
            · exact .inr p₁
            · exact absurd p₁ hao
          · rcases q₂ with q₂ | q₂ | q₂
            · exact absurd q₂ hbo
            · exact .inl q₂.symm
            · exact .inr q₂

/-! ## Liveness from deletes alone -/

theorem dead_H_del {S H : List Op} {e : Edge} {x : OpId} (hd : e.dst = .atom x) (hS : e.dead S = false)
    (hno : ∀ q ∈ H, q ∉ S → q.raw ≠ .del x) : e.dead H = false := by
  unfold Edge.dead at *
  rw [hd] at hS ⊢
  simp only at hS ⊢
  rw [List.any_eq_false] at hS ⊢
  intro q hq h
  by_cases hqS : q ∈ S
  · exact hS q hqS h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hno q hq hqS h.1

/-- A line alive in `S` that no op outside `S` deletes is alive in `H`, when
`H` has no zombie. -/
theorem alive_H_del {S H : List Op} (hsub : ∀ o ∈ S, o ∈ H) (hz : graggleZombie H = false)
    {x : OpId} (hx : alive S x = true) (hno : ∀ q ∈ H, q ∉ S → q.raw ≠ .del x) :
    alive H x = true := by
  unfold alive at hx ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨hi, hall⟩ := hx
  obtain ⟨o, ho, hox, u, v, hr⟩ := Proof.mem_inserted.1 hi
  have hiH : x ∈ inserted H := Proof.mem_inserted.2 ⟨o, hsub o ho, hox, u, v, hr⟩
  let e0 : Edge := ⟨u, .atom o.id, o⟩
  have he0S : e0 ∈ incoming S x := by
    unfold incoming
    refine List.mem_filter.2 ⟨ds_mem_edges.2 ⟨o, ho, u, v, hr, .inl rfl⟩, ?_⟩
    simp [e0, hox]
  have hd0 : e0.dst = .atom x := by simp [e0, hox]
  have hS0 : e0.dead S = false := by
    have := List.all_eq_true.1 hall e0 he0S
    simpa using this
  have hH0 : e0.dead H = false := dead_H_del hd0 hS0 hno
  have he0H : e0 ∈ incoming H x := by
    unfold incoming
    refine List.mem_filter.2 ⟨ds_mem_edges.2 ⟨o, hsub o ho, u, v, hr, .inl rfl⟩, ?_⟩
    simp [e0, hox]
  have hnz := List.any_eq_false.1 hz x hiH
  have hlive : (incoming H x).any (fun e => !e.dead H) = true :=
    List.any_eq_true.2 ⟨e0, he0H, by simp [hH0]⟩
  have hnodead : (incoming H x).any (·.dead H) = false := by
    cases h : (incoming H x).any (·.dead H)
    · rfl
    · exact absurd (by rw [h, hlive]; rfl) hnz
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hiH, List.all_eq_true.2 fun e he => ?_⟩
  have := List.any_eq_false.1 hnodead e he
  simpa using this

/-! ## `DeclS1Edge` -/

theorem declS1Edge : DeclS1Edge := by
  intro H S d d' X a b hH hsub hdc hSd hHd ha hb ⟨i, hXi⟩ hU
  have hsubm : ∀ o ∈ S, o ∈ H := fun o ho => hsub.subset ho
  have hS := hist_sub hH hsub hdc
  have GS := (graggle_iff_spec hS d).2 hSd
  have GH := (graggle_iff_spec hH d').2 hHd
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
    (GH.2.1 x).2 (alive_H_del hsubm GH.1 ((GS.2.1 x).1 (hXsub.subset hx))
      (fun q hq hqS hdel => hU q hq hqS x (.inl hx) (by simp [edgeAtoms, hdel])))
  have irrH : ∀ x ∈ d', ¬ Reach H (.atom x) (.atom x) := fun x hx => GH.2.2.2.2 x ((GH.2.1 x).1 hx)
  have irrS : ∀ x ∈ d, ¬ Reach S (.atom x) (.atom x) := fun x hx => GS.2.2.2.2 x ((GS.2.1 x).1 hx)
  have L1 : ∀ y, Reach H (.atom a) (.atom y) → Reach H (.atom y) (.atom b) → InSpan S X y :=
    fun y h₁ h₂ => ds_invE hH hS hsubm hU ha hb (irrH b (aliveX b (List.mem_of_getLast? hb)))
      hH (fun _ h => h) y
      (ds_reach_mono_ops (fun _ h => List.mem_append_right S h) h₁)
      (ds_reach_mono_ops (fun _ h => List.mem_append_right S h) h₂)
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

/-- `DeclS1Span` is the special case: its hypothesis implies `DeclS1Edge`'s. -/
theorem declS1Span_of_edge : DeclS1Span := by
  intro H S d d' X hH hsub hdc hSd hHd hX hXi hU
  obtain ⟨a, ha⟩ : ∃ a, X.head? = some a := by
    cases X with
    | nil => exact absurd rfl hX
    | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, X.getLast? = some b := by
    cases h : X.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hX
    | some b => exact ⟨b, rfl⟩
  exact declS1Edge H S d d' X a b hH hsub hdc hSd hHd ha hb hXi
    (fun o ho hoS y hy hy' => hU o ho hoS y hy (edgeAtoms_sub a b o y hy'))

end Mochi.Decl
