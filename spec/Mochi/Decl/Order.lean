import Mochi.Lines.Main
import Mochi.Lines.Proof.Compact
import Mochi.Search.Lean

/-!
# C25 P3: new declarations at the same place, ordered by landing

`docs/proof-plan-c25.md`, P3, option (A) of C25-D3. Two agents add
declarations at the same place of one Lean file (between the same two
declarations of their views). The second to land is *rebased*: its past grows
by the changes that added main's new declarations there, and its snapshot is
its text with main's blocks spliced in before its own, taken against that
larger view. Brute force: `tools/decl_order_check.py` (120,721 histories, 0
failures; the three mutants fail about 52,000 times each).

## The lines-level statement

Main's history is `M`, clean with document `dM`. The rebased snapshot is
`Ds ++ Is`: deletes of the lines the agent replaced (a proof edits body lines
of the declaration it proves), then inserts, each placed after the line just
above it in the agent's text and before the next line of its view (as
`snapshot` does). `d'` is the serial result: main's document without the
replaced lines, with each new line right after its up-context and before the
next old line. `Rebased` records what the rebase guarantees:

* `ins`: in `d'`, each new line comes right after its up-context (`After`)
  and its down-context is the next line that is not new (`NextOld`). The
  agent's text has this shape against its view; rebasing makes the view
  contain every line main has at the agent's places, so it holds in main too.
* `dels`: the agent deletes lines of `dM`, and saw every insert just before
  them (no unseen change edited the declaration it proves: two agents
  proving one declaration still conflict).
* `keep`: `d'` without the new lines is `dM` without the replaced lines.

Theorems:

* `declOrder_clean`: after the landing main is clean and denotes `d'`.
* `declOrder_eq`: the serial result is determined: two documents meeting
  `Rebased` for the same landing are equal.
* `declOrder_keeps`, `declOrder_only`: every line of main except the replaced
  ones is still there, and nothing else is.

## The Lean condition (C25-D3)

Distinct names and no uses between the blocks is not enough for Lean: a block
can change how later code elaborates without naming it (an `instance`, an
attribute such as `@[simp]`, `notation`, `macro`, `syntax`, `open`,
`set_option`, `section`, `namespace`, `variable`). `plainBlock` is the gate:
every command line of the block is a `theorem`, `lemma`, `def`, `abbrev`,
`structure` or `inductive` declaration with no attribute, by C9's line
classifier (`Mochi.Search.classify`). Blocks that fail it conflict as today.
-/

namespace Mochi.Decl.Order

open Mochi.Lines

/-! ## Statement -/

/-- In `d`, `c` comes right after `u` (`.start`: `c` is first). -/
def After (d : Doc) (u : Anchor) (c : OpId) : Prop :=
  (u = .start ∧ ∃ q, d = c :: q) ∨ ∃ y p q, u = .atom y ∧ d = p ++ y :: c :: q

/-- In `d`, `v` is the first line after `c` that is not in `N` (`.stop`: none is). -/
def NextOld (N : List OpId) (d : Doc) (c : OpId) (v : Anchor) : Prop :=
  ∃ p m q, d = p ++ c :: (m ++ q) ∧ (∀ y ∈ m, y ∈ N) ∧
    ((q = [] ∧ v = .stop) ∨ ∃ z q', q = z :: q' ∧ z ∉ N ∧ v = .atom z)

/-- The lines a list of ops inserts, by id. -/
def newIds (Is : List Op) : List OpId := Is.map (·.id)

/-- A rebased landing of `Ds ++ Is` on main `M` (see the module doc). -/
structure Rebased (M Ds Is : List Op) (dM d' : Doc) : Prop where
  hist : Hist (M ++ Ds ++ Is)
  main : SpecDenotes M dM
  dels : ∀ q ∈ Ds, ∃ x, q.raw = .del x ∧ x ∈ dM ∧
    ∀ p ∈ M, ∀ u, p.raw = .ins u (.atom x) → p.id ∈ q.past
  ins : ∀ o ∈ Is, ∃ u v, o.raw = .ins u v ∧ After d' u o.id ∧ NextOld (newIds Is) d' o.id v
  keep : d'.filter (· ∉ newIds Is) = dM.filter (· ∉ Proof.deleted Ds)
  nodup : d'.Nodup

/-! ## List helpers -/

theorem split_unique {α} {x : α} : ∀ {p₁ q₁ p₂ q₂ : List α},
    (p₁ ++ x :: q₁).Nodup → p₁ ++ x :: q₁ = p₂ ++ x :: q₂ → p₁ = p₂ ∧ q₁ = q₂
  | [], q₁, [], q₂, _, h => ⟨rfl, by simpa using h⟩
  | [], q₁, z :: p₂, q₂, hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd (by simp) (List.nodup_cons.1 hn).1
  | a :: p₁, q₁, [], q₂, hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [List.cons_append] at hn
    exact absurd (by simp) (List.nodup_cons.1 hn).1
  | a :: p₁, q₁, b :: p₂, q₂, hn, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [List.cons_append] at hn
    obtain ⟨h1, h2⟩ := split_unique (List.nodup_cons.1 hn).2 h
    exact ⟨by rw [h1], h2⟩

theorem live_cons_true (y : OpId) (b : State) : State.live ((y, true) :: b) = y :: b.live := by
  simp [State.live]

theorem live_append (a b : State) : State.live (a ++ b) = a.live ++ b.live := by
  simp [State.live, List.filterMap_append]

theorem live_del (s : State) (x : OpId) :
    State.live (s.map fun p => (p.1, p.2 && p.1 != x)) = s.live.filter (· ≠ x) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨y, b⟩ := p
    cases b <;> by_cases hy : y = x <;> simp_all [State.live]

theorem live_nodup {s : State} (h : s.ids.Nodup) : s.live.Nodup :=
  h.sublist (Sound.live_sublist s)

theorem inv_of_runs {l : List Op} {s : State} (h : s ∈ runs l []) : Sound.Inv l s := by
  have hi0 : Sound.Inv [] [] :=
    ⟨List.nodup_nil, by simp [State.ids, inserted], by simp, by simp [Sound.deleted], by simp [edges]⟩
  simpa using Sound.inv_runs l [] [] s hi0 h

theorem reach_mono {A B : List Op} (h : ∀ e ∈ edges A, e ∈ edges B) {a b : Anchor}
    (r : Reach A a b) : Reach B a b := by
  induction r with
  | edge he => exact .edge (h _ he)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem edges_sub_append (A B : List Op) : ∀ e ∈ edges A, e ∈ edges (A ++ B) := by
  intro e he
  unfold edges at *
  rw [List.flatMap_append]; exact List.mem_append_left _ he

/-! ## Facts from a rebased landing -/

section
variable {M Ds Is : List Op} {dM d' : Doc} (R : Rebased M Ds Is dM d')
include R

theorem hist_main : Hist M :=
  Incr.hist_prefix (B := Ds ++ Is) (by rw [← List.append_assoc]; exact R.hist)


/-- A line of `d'` that is not new is a line of `dM` that the agent keeps. -/
theorem old_mem {z : OpId} (hz : z ∈ d') (hn : z ∉ newIds Is) :
    z ∈ dM ∧ z ∉ Proof.deleted Ds := by
  have : z ∈ d'.filter (· ∉ newIds Is) := List.mem_filter.2 ⟨hz, by simpa using hn⟩
  rw [R.keep] at this
  simpa using List.mem_filter.1 this

/-- A new line's down-context, if a line, is a kept line of `dM`. -/
theorem down_old {o : Op} {u v : Anchor} {c : OpId} (hr : o.raw = .ins u v)
    (hn : NextOld (newIds Is) d' c v) (z : OpId) (hz : v = .atom z) :
    z ∈ dM ∧ z ∉ Proof.deleted Ds ∧ z ∉ newIds Is := by
  obtain ⟨p, m, q, hd, -, hq⟩ := hn
  rcases hq with ⟨-, rfl⟩ | ⟨z', q', rfl, hzn, rfl⟩
  · cases hz
  · cases hz
    have hmem : z ∈ d' := by rw [hd]; simp
    exact ⟨(old_mem R hmem hzn).1, (old_mem R hmem hzn).2, hzn⟩

end

/-! ## The serial explanation -/

section
variable {M Ds Is : List Op} {dM d' : Doc} (R : Rebased M Ds Is dM d')
include R

theorem run_main : ∃ s ∈ runs M [], s.live = dM := by
  obtain ⟨s, hs, -⟩ := Proof.hist_run (hist_main R)
  have he : Exec M s.live :=
    ⟨M, List.Perm.refl _, Proof.respects_of_pairwise (Proof.hist_basic (hist_main R)).2.2.1, s, hs, rfl⟩
  exact ⟨s, hs, R.main.2.2 _ he⟩

theorem run_dels : ∀ (D₂ D₁ : List Op), Ds = D₁ ++ D₂ → ∀ s ∈ runs (M ++ D₁) [],
    s.live = dM.filter (· ∉ Proof.deleted D₁) →
    ∃ s' ∈ runs (M ++ Ds) [], s'.live = dM.filter (· ∉ Proof.deleted Ds)
  | [], D₁, hD, s, hs, hl => by
    rw [List.append_nil] at hD; subst hD; exact ⟨s, hs, hl⟩
  | q :: D₂, D₁, hD, s, hs, hl => by
    obtain ⟨x, hr, hx, -⟩ := R.dels q (by rw [hD]; simp)
    have hi := inv_of_runs hs
    have hxs : x ∈ s.ids := by
      rw [hi.mem, Proof.inserted_append]
      exact List.mem_append_left _ (Proof.mem_exec R.main.2.1 hx)
    have hs' := Proof.runs_snoc hs (Proof.step_del_mem hr hxs)
    refine run_dels D₂ (D₁ ++ [q]) (by rw [hD]; simp) _ (by simpa using hs') ?_
    rw [live_del, hl, List.filter_filter, Proof.deleted_append, Proof.deleted_del hr]
    apply List.filter_congr
    intro y _
    simp [and_comm]

theorem run_ins : ∀ (I₂ I₁ : List Op), Is = I₁ ++ I₂ → ∀ s ∈ runs (M ++ Ds ++ I₁) [],
    s.live = d'.filter (fun y => y ∉ newIds Is ∨ y ∈ newIds I₁) →
    ∃ s' ∈ runs (M ++ Ds ++ Is) [], s'.live = d'
  | [], I₁, hI, s, hs, hl => by
    rw [List.append_nil] at hI; subst hI
    refine ⟨s, hs, ?_⟩
    rw [hl, List.filter_eq_self.2]
    intro y _; by_cases h : y ∈ newIds Is <;> simp [h]
  | o :: I₂, I₁, hI, s, hs, hl => by
    have ho : o ∈ Is := by rw [hI]; simp
    obtain ⟨u, v, hr, haft, hnext⟩ := R.ins o ho
    obtain ⟨hnd, hpast, hord, hirr⟩ := Proof.hist_basic R.hist
    have hi := inv_of_runs hs
    -- `o`'s line is new to the state
    have hndI : (newIds Is).Nodup := by
      rw [List.map_append, List.map_append] at hnd
      exact (List.nodup_append.1 hnd).2.1
    have hoN : o.id ∈ newIds Is := List.mem_map_of_mem ho
    have hoI₁ : o.id ∉ newIds I₁ := by
      intro h
      have : (newIds I₁ ++ newIds (o :: I₂)).Nodup := by
        rw [newIds, newIds, ← List.map_append, ← hI]; exact hndI
      exact (List.nodup_append.1 this).2.2 _ h _ (by simp [newIds]) rfl
    have hfresh : o.id ∉ s.ids := by
      rw [hi.mem]
      intro h
      obtain ⟨p, hp, hpid, -⟩ := Proof.mem_inserted.1 h
      have : ((M ++ Ds ++ I₁).map (·.id) ++ (o :: I₂).map (·.id)).Nodup := by
        have h' := hnd; rw [hI] at h'; simpa [List.map_append, List.append_assoc] using h'
      exact (List.nodup_append.1 this).2.2 _ (List.mem_map_of_mem hp) _ (by simp) hpid
    -- the predicates before and after
    let P : OpId → Prop := fun y => y ∉ newIds Is ∨ y ∈ newIds I₁
    have hPc : ¬ P o.id := by simp [P, hoN, hoI₁]
    have hP' : ∀ y, (y ∉ newIds Is ∨ y ∈ newIds (I₁ ++ [o])) ↔ (P y ∨ y = o.id) := by
      intro y; simp [P, newIds, or_assoc]
    have hsnoc : I₁ ++ o :: I₂ = (I₁ ++ [o]) ++ I₂ := by simp
    have hcont : ∀ t ∈ step o s, (t.live = d'.filter (fun y => y ∉ newIds Is ∨ y ∈ newIds (I₁ ++ [o]))) →
        ∃ s' ∈ runs (M ++ Ds ++ Is) [], s'.live = d' := by
      intro t ht htl
      refine run_ins I₂ (I₁ ++ [o]) (by rw [hI, hsnoc]) t ?_ htl
      have := Proof.runs_snoc hs ht
      simpa using this
    -- the new line's down-context lies in what follows its place
    have hlive_ids : ∀ {b : State} {z : OpId}, z ∈ b.live → Anchor.atom z ∈ b.ids.map .atom ++ [.stop] := by
      intro b z hz; exact List.mem_append_left _ (List.mem_map_of_mem (Proof.mem_live hz))
    rcases haft with ⟨rfl, q, hq⟩ | ⟨y, p, q, rfl, hd⟩
    · -- first line of the file
      have hcq : o.id ∉ q := by have := R.nodup; rw [hq] at this; exact (List.nodup_cons.1 this).1
      have hsl : s.live = q.filter P := by
        rw [hl, hq, List.filter_cons_of_neg (by simp [hoN, hoI₁])]
      have hv : v ∈ s.ids.map .atom ++ [.stop] := by
        obtain ⟨p', m, qq, hd', hm, hqq⟩ := hnext
        have hsplit := split_unique (p₁ := []) (by rw [← hq]; exact R.nodup) (hq.symm.trans hd')
        rcases hqq with ⟨-, rfl⟩ | ⟨z, q', rfl, hzn, rfl⟩
        · simp
        · apply hlive_ids
          rw [hsl, List.mem_filter, hsplit.2]
          exact ⟨by simp, by simp [P, hzn]⟩
      have ht := Proof.step_ins_mem (a := []) (b := s) hr (by simpa using hfresh) (by simpa using hi.nodup)
        (by simp) (by simpa using hv)
      refine hcont _ ht ?_
      rw [List.nil_append, live_cons_true, hsl, hq, List.filter_cons_of_pos (by simp [hP'])]
      congr 1
      apply List.filter_congr
      intro y hy
      have : y ≠ o.id := fun e => hcq (e ▸ hy)
      simp [hP', this]
    · -- right after line `y`
      have hnd' := R.nodup
      have hy : P y := by
        by_cases hyN : y ∈ newIds Is
        · right
          obtain ⟨hyp, -⟩ := Proof.ins_saw_ctx R.hist o (by simp [ho]) _ v hr y (.inl rfl)
          obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hyN
          rw [hI] at ho'
          rcases List.mem_append.1 ho' with h | h
          · exact List.mem_map_of_mem h
          · exfalso
            rcases List.mem_cons.1 h with rfl | h
            · exact hirr _ (by simp [ho]) hyp
            · have hpw : (I₁ ++ o :: I₂).Pairwise (fun a b => b.id ∉ a.past) := by
                rw [← hI]; exact (List.pairwise_append.1 hord).2.1
              exact (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 _ h hyp
        · exact .inl hyN
      have hyl : (y, true) ∈ s := by
        rw [← Sound.mem_live, hl, List.mem_filter, hd]; exact ⟨by simp, by simpa using hy⟩
      obtain ⟨a₀, b, rfl⟩ := List.append_of_mem hyl
      have hpo : o.id ∉ p := by
        intro h; rw [hd] at hnd'
        exact (List.nodup_append.1 hnd').2.2 _ h _ (by simp) rfl
      have hqo : o.id ∉ q := by
        rw [hd] at hnd'
        exact (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).2).1
      have hfp : p.filter P = p.filter (fun y => y ∉ newIds Is ∨ y ∈ newIds (I₁ ++ [o])) := by
        apply List.filter_congr; intro z hz
        have : z ≠ o.id := fun e => hpo (e ▸ hz); simp [hP', this]
      have hfq : q.filter P = q.filter (fun y => y ∉ newIds Is ∨ y ∈ newIds (I₁ ++ [o])) := by
        apply List.filter_congr; intro z hz
        have : z ≠ o.id := fun e => hqo (e ▸ hz); simp [hP', this]
      have hl' : State.live a₀ ++ y :: State.live b = p.filter P ++ y :: q.filter P := by
        rw [← live_cons_true, ← live_append, hl, hd, List.filter_append,
          List.filter_cons_of_pos (by simpa using hy), List.filter_cons_of_neg (by simp [hoN, hoI₁])]
      have hsplit := split_unique (by rw [← live_cons_true, ← live_append]; exact live_nodup hi.nodup) hl'
      have hv : v ∈ (State.ids b).map .atom ++ [.stop] := by
        obtain ⟨p', m, qq, hd', hm, hqq⟩ := hnext
        have hs2 := split_unique (p₁ := p ++ [y]) (by simpa [hd] using hnd') (by simpa [hd] using hd')
        rcases hqq with ⟨-, rfl⟩ | ⟨z, q', rfl, hzn, rfl⟩
        · simp
        · apply hlive_ids
          rw [hsplit.2, List.mem_filter, hs2.2]
          exact ⟨by simp, by simp [P, hzn]⟩
      have ht := Proof.step_ins_mem (a := a₀ ++ [(y, true)]) (b := b) hr (by simpa using hfresh)
        (by simpa using hi.nodup) (by simp [State.ids]) hv
      refine hcont _ (by simpa using ht) ?_
      rw [live_append, live_cons_true, live_cons_true, hsplit.1, hsplit.2, hd, List.filter_append,
        List.filter_cons_of_pos (by simp [hP', hy]), List.filter_cons_of_pos (by simp [hP']), ← hfp, ← hfq]

theorem exec_rebased : Exec (M ++ Ds ++ Is) d' := by
  obtain ⟨s₀, h₀, hl₀⟩ := run_main R
  obtain ⟨s₁, h₁, hl₁⟩ := run_dels R Ds [] (by simp) s₀ (by simpa using h₀) (by rw [hl₀]; exact (List.filter_eq_self.2 (by simp [Proof.deleted])).symm)
  obtain ⟨s₂, h₂, hl₂⟩ := run_ins R Is [] (by simp) s₁ (by simpa using h₁) (by
    rw [hl₁, ← R.keep]; apply List.filter_congr; intro y _; simp [newIds])
  exact ⟨_, List.Perm.refl _, Proof.respects_of_pairwise (Proof.hist_basic R.hist).2.2.1, s₂, h₂, hl₂⟩

/-! ## No deletion conflict -/

theorem zombie_rebased : zombie (M ++ Ds ++ Is) = false := by
  cases hz : zombie (M ++ Ds ++ Is)
  · rfl
  exfalso
  obtain ⟨x, ⟨o, ho, hor⟩, p, hp, u, hpr, hn⟩ := Proof.zombie_true.1 hz
  have hdM := (Sound.exec_sound_parts R.main.2.1).2.1
  -- an insert of the snapshot puts its line before a kept line of `dM`
  have hIs : p ∈ Is → x ∈ dM ∧ x ∉ Proof.deleted Ds := by
    intro hpI
    obtain ⟨u', v', hr', -, hnx⟩ := R.ins p hpI
    rw [hpr] at hr'; cases hr'
    have := down_old R hpr hnx x rfl
    exact ⟨this.1, this.2.1⟩
  have hDs : p ∉ Ds := by
    intro hpD; obtain ⟨y, hy, -⟩ := R.dels p hpD; rw [hpr] at hy; cases hy
  simp only [List.mem_append] at ho hp
  rcases ho with (hoM | hoD) | hoI
  · have hxd : x ∉ dM := fun h => ((hdM x).1 h).2 o (by simp [hoM]) hor
    rcases hp with (hpM | hpD) | hpI
    · have hzM : zombie M = true := Proof.zombie_true.2 ⟨x, ⟨o, hoM, hor⟩, p, hpM, u, hpr,
        fun ⟨q, hq, hqr, hqp⟩ => hn ⟨q, by simp [hq], hqr, hqp⟩⟩
      rw [R.main.1] at hzM; cases hzM
    · exact hDs hpD
    · exact hxd (hIs hpI).1
  · obtain ⟨x', hr', -, hsaw⟩ := R.dels o hoD
    rw [hor] at hr'; cases hr'
    rcases hp with (hpM | hpD) | hpI
    · exact hn ⟨o, by simp [hoD], hor, hsaw p hpM u hpr⟩
    · exact hDs hpD
    · exact (hIs hpI).2 (Proof.mem_deleted.2 ⟨o, hoD, hor⟩)
  · obtain ⟨u', v', hr', -⟩ := R.ins o hoI; rw [hor] at hr'; cases hr'

/-! ## Adjacent lines are ordered -/

theorem reach_rebased : d'.Pairwise (fun a b => Reach (M ++ Ds ++ Is) (.atom a) (.atom b)) := by
  apply pairwise_of_adjacent (fun _ _ _ h₁ h₂ => .trans h₁ h₂)
  intro p s a b hd
  have hnd := R.nodup
  by_cases hbN : b ∈ newIds Is
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hbN
    obtain ⟨u, v, hr, haft, -⟩ := R.ins o ho
    rcases haft with ⟨rfl, q, hq⟩ | ⟨y, p', q, rfl, hd'⟩
    · have := split_unique (p₁ := p ++ [a]) (p₂ := []) (by simpa [hd] using hnd)
        (by rw [List.nil_append, ← hq, hd]; simp)
      simp at this
    · have := split_unique (p₁ := p ++ [a]) (p₂ := p' ++ [y]) (by simpa [hd] using hnd)
        (by rw [List.append_assoc, List.append_assoc]; simpa [hd] using hd')
      have hay : a = y := by simpa using (List.append_inj' this.1 rfl).2
      subst hay
      exact .edge (Proof.own_edge_mem (by simp [ho]) hr)
  · by_cases haN : a ∈ newIds Is
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 haN
      obtain ⟨u, v, hr, -, p', m, q, hd', hm, hq⟩ := R.ins o ho
      have hs := split_unique (by rw [← hd]; exact hnd) (hd.symm.trans hd')
      cases m with
      | cons y m' =>
        simp only [List.cons_append, List.cons.injEq] at hs
        obtain ⟨-, rfl, -⟩ := hs
        exact absurd (hm _ (by simp)) hbN
      | nil =>
        rcases hq with ⟨rfl, -⟩ | ⟨z, q', rfl, -, rfl⟩
        · simp at hs
        · simp only [List.nil_append, List.cons.injEq] at hs
          obtain ⟨-, rfl, -⟩ := hs
          exact .edge (Proof.down_edge_mem (by simp [ho]) hr)
    · have hab : [a, b].Sublist (d'.filter (· ∉ newIds Is)) := by
        have : [a, b].Sublist d' := by rw [hd]; simp
        simpa [haN, hbN] using this.filter (fun y => decide (y ∉ newIds Is))
      rw [R.keep] at hab
      have hgM := (graggle_iff_spec (hist_main R) dM).2 R.main
      have hpw := hgM.2.2.2.1.sublist (hab.trans List.filter_sublist)
      have hr : Reach M (.atom a) (.atom b) := List.rel_of_pairwise_cons hpw (by simp)
      exact reach_mono (by rw [List.append_assoc]; exact edges_sub_append M (Ds ++ Is)) hr

/-! ## The theorems -/

/-- **P3.** After a rebased landing, main is clean and its document is the
serial result `d'`. -/
theorem declOrder_clean : SpecDenotes (M ++ Ds ++ Is) d' := by
  have hz := zombie_rebased R
  have he := exec_rebased R
  obtain ⟨-, hmem, -, hacyc⟩ := Sound.exec_sound_parts he
  refine (graggle_iff_spec R.hist d').1 ⟨by rw [zombie_iff R.hist]; exact hz, ?_, R.nodup,
    reach_rebased R, ?_⟩
  · intro x; rw [alive_iff_live R.hist hz, hmem]; rfl
  · intro x hx
    rw [alive_iff_live R.hist hz] at hx
    exact hacyc x ((hmem x).2 hx)

/-- Every line of main except the replaced ones is still there. -/
theorem declOrder_keeps {y : OpId} (hy : y ∈ dM) (hk : y ∉ Proof.deleted Ds) : y ∈ d' := by
  have : y ∈ dM.filter (· ∉ Proof.deleted Ds) := List.mem_filter.2 ⟨hy, by simpa using hk⟩
  rw [← R.keep] at this
  exact (List.mem_filter.1 this).1

/-- Every line of `d'` is a line of main or one of the agent's new lines. -/
theorem declOrder_only {y : OpId} (hy : y ∈ d') : y ∈ dM ∨ y ∈ newIds Is := by
  by_cases h : y ∈ newIds Is
  · exact .inr h
  · exact .inl (old_mem R hy h).1

end

/-- The serial result is determined by the landing. -/
theorem declOrder_eq {M Ds Is : List Op} {dM d₁ d₂ : Doc}
    (R₁ : Rebased M Ds Is dM d₁) (R₂ : Rebased M Ds Is dM d₂) : d₁ = d₂ :=
  ((declOrder_clean R₂).2.2 d₁ (declOrder_clean R₁).2.1)

/-! ## The Lean gate (C25-D3) -/

open Mochi.Search in
/-- Declaration kinds that do not change how other code elaborates. -/
def plainKinds : List String := ["theorem", "lemma", "def", "abbrev", "structure", "inductive"]

open Mochi.Search in
/-- One line's code (comments removed): a continuation or blank, or a plain
declaration with no attribute. -/
def plainLine (code : Bytes) : Bool :=
  match classify code with
  | none => true
  | some (.decl kw _) => plainKinds.contains kw && !((words code).head?.any fun w => w.take 2 == [64, 91])
  | some _ => false

open Mochi.Search in
/-- A block qualifies for ordering only if every line is `plainLine`. -/
def plainBlock (codes : List Bytes) : Bool := codes.all plainLine

open Mochi.Search in
private def enc (s : String) : Bytes := s.toUTF8.toList

#guard plainBlock (["theorem foo : 1 = 1 := rfl", "", "def bar := 2", "  by simp"].map enc)
#guard plainBlock (["private theorem foo : True := trivial"].map enc)
#guard !plainBlock (["@[simp] theorem foo : 1 = 1 := rfl"].map enc)
#guard !plainBlock (["@[simp]", "theorem foo : 1 = 1 := rfl"].map enc)
#guard !plainBlock (["instance : Inhabited Nat := ⟨0⟩"].map enc)
#guard !plainBlock (["notation \"⊤\" => True"].map enc)
#guard !plainBlock (["open Foo"].map enc)
#guard !plainBlock (["set_option maxHeartbeats 0"].map enc)
#guard !plainBlock (["namespace Foo"].map enc)
#guard !plainBlock (["variable (n : Nat)"].map enc)
#guard !plainBlock (["attribute [simp] foo"].map enc)
#guard !plainBlock (["class Foo where"].map enc)
#guard !plainBlock (["macro \"x\" : term => `(1)"].map enc)

end Mochi.Decl.Order
