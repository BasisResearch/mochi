import Mochi.Tree.Graph

/-!
# Helpers for `tree_iff_spec`

1. The live view of a schedule at `f` is the effect of the last op on `f`.
2. In an hb-respecting schedule that op is *maximal*: no op on `f` saw it,
   so its candidate is alive.
3. Any maximal op can be made last: schedule the ops not above it first.
4. A tree with no zombie directory and no cycle is rooted, since following
   parents inside a finite set of inodes must revisit one.
-/

namespace Mochi.Tree.Proof

open Mochi.Tree

/-! ## Histories -/

theorem hist_basic {ops : List Op} (h : Hist ops) :
    (ops.map (·.id)).Nodup ∧ (∀ c ∈ ops, ∀ i ∈ c.past, i ∈ ops.map (·.id)) ∧
    ops.Pairwise (fun a b => b.id ∉ a.past) ∧ (∀ c ∈ ops, c.id ∉ c.past) ∧
    (∀ p ∈ ops, ∀ q ∈ ops, p.id ∈ q.past → ∀ i ∈ p.past, i ∈ q.past) := by
  induction h with
  | nil => simp
  | @snoc ops o t _ hfresh hpast htrans _ _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
    · intro p hp q hq hpq
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hp with hp | hp
        · exact h5 p hp q hq hpq
        · rw [List.mem_singleton.1 hp] at hpq
          exact absurd (h2 q hq _ hpq) hfresh
      · rw [List.mem_singleton.1 hq] at hpq ⊢
        rcases List.mem_append.1 hp with hp | hp
        · exact htrans p hp hpq
        · rw [List.mem_singleton.1 hp] at hpq
          exact absurd (hpast _ hpq) hfresh

theorem respects_iff : ∀ {l : List Op},
    respects l = true ↔ l.Pairwise (fun a b => b.id ∉ a.past)
  | [] => by simp [respects]
  | o :: l => by
    rw [List.pairwise_cons, ← respects_iff]
    simp [respects, hb]

/-! ## The live view of a schedule -/

theorem live_step (o : Op) (s : State) (f : Inode) :
    (step o s).live f = if f = o.inode then o.effect else s.live f := by
  unfold State.live step
  by_cases hf : f = o.inode
  · simp only [hf, ite_true]
    cases o.effect with
    | some l => rfl
    | none => cases s o.inode <;> rfl
  · simp only [hf, ite_false]

/-- `o` is the last op on `f` in `l`. -/
def LastOn (f : Inode) (l : List Op) (o : Op) : Prop :=
  ∃ a b, l = a ++ o :: b ∧ o.inode = f ∧ ∀ q ∈ b, q.inode ≠ f

theorem live_run (f : Inode) : ∀ (l : List Op) (s : State),
    ((∀ q ∈ l, q.inode ≠ f) ∧ (run l s).live f = s.live f) ∨
    ∃ o, LastOn f l o ∧ (run l s).live f = o.effect
  | [], s => Or.inl ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | o :: l, s => by
    have hrun : run (o :: l) s = run l (step o s) := rfl
    rw [hrun]
    rcases live_run f l (step o s) with ⟨hno, he⟩ | ⟨o', ⟨a, b, hl, hi, hb⟩, he⟩
    · rw [he, live_step]
      by_cases hf : f = o.inode
      · have e : (if f = o.inode then o.effect else s.live f) = o.effect := by simp [hf]
        rw [e]
        exact Or.inr ⟨o, ⟨[], l, rfl, hf.symm, hno⟩, rfl⟩
      · have e : (if f = o.inode then o.effect else s.live f) = s.live f := by simp [hf]
        rw [e]
        refine Or.inl ⟨fun q hq => ?_, rfl⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact fun e => hf e.symm
        · exact hno q hq
    · exact Or.inr ⟨o', ⟨o :: a, b, by rw [hl]; rfl, hi, hb⟩, he⟩

/-! ## Maximal ops -/

/-- No op on the same inode saw `m`. -/
def Max (ops : List Op) (m : Op) : Prop := ∀ q ∈ ops, q.inode = m.inode → m.id ∉ q.past

theorem alive_iff {ops : List Op} {f : Inode} {x : Option Loc} :
    Alive ops f x ↔ ∃ m ∈ ops, m.inode = f ∧ Max ops m ∧ m.effect = x := by
  constructor
  · rintro ⟨c, hc, hi, hd, ht⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc
    refine ⟨m, hm, hi, fun q hq hqi hpast => ?_, ht⟩
    have : Cand.dead ops ⟨m.inode, m.effect, m⟩ = true :=
      List.any_eq_true.2 ⟨q, hq, by simp [hqi, hb]; exact hpast⟩
    rw [hd] at this; cases this
  · rintro ⟨m, hm, hi, hmax, he⟩
    refine ⟨⟨m.inode, m.effect, m⟩, List.mem_map.2 ⟨m, hm, rfl⟩, hi, ?_, he⟩
    cases hd : Cand.dead ops ⟨m.inode, m.effect, m⟩
    · rfl
    · obtain ⟨q, hq, hc⟩ := List.any_eq_true.1 hd
      simp only [Bool.and_eq_true, beq_iff_eq, hb] at hc
      exact absurd (List.contains_iff_mem.1 hc.2) (hmax q hq hc.1)

/-- The last op on `f` of an hb-respecting schedule is maximal. -/
theorem last_max {ops l : List Op} (hirr : ∀ c ∈ ops, c.id ∉ c.past) (hp : l.Perm ops)
    (hr : respects l = true) {f : Inode} {o : Op} (hlast : LastOn f l o) : Max ops o := by
  obtain ⟨a, b, rfl, hi, hb⟩ := hlast
  intro q hq hqi hpast
  have hq' := hp.mem_iff.2 hq
  rcases List.mem_append.1 hq' with hqa | hqb
  · have := (List.pairwise_append.1 (respects_iff.1 hr)).2.2 q hqa o (List.mem_cons_self ..)
    exact this hpast
  · rcases List.mem_cons.1 hqb with rfl | hqb
    · exact hirr q hq hpast
    · exact hb q hqb (hqi.trans hi)

/-- Any maximal op can be scheduled last on its inode. -/
theorem max_last {ops : List Op} (h : Hist ops) {m : Op} (hm : m ∈ ops) (hmax : Max ops m) :
    ∃ l, l.Perm ops ∧ respects l = true ∧ LastOn m.inode l m := by
  obtain ⟨hnd, -, hord, -, htr⟩ := hist_basic h
  let up : Op → Bool := fun q => decide (q = m) || q.past.contains m.id
  let U := ops.filter up
  let D := ops.filter (fun q => !up q)
  have hup : ∀ q, up q = true ↔ (q = m ∨ m.id ∈ q.past) := by
    intro q; simp [up]
  have hnodup : ops.Nodup := hnd.of_map _ (fun a b hab e => hab (e ▸ rfl))
  refine ⟨D ++ U, ?_, ?_, ?_⟩
  · exact List.perm_append_comm.trans (List.filter_append_perm up ops)
  · rw [respects_iff, List.pairwise_append]
    refine ⟨hord.filter _, hord.filter _, ?_⟩
    intro x hx y hy hyx
    have hx' := List.mem_filter.1 hx
    have hy' := List.mem_filter.1 hy
    have hxu : ¬ (x = m ∨ m.id ∈ x.past) := fun e => by
      have := (hup x).2 e; simp [this] at hx'
    rcases (hup y).1 hy'.2 with rfl | hmy
    · exact hxu (Or.inr hyx)
    · exact hxu (Or.inr (htr y hy'.1 x hx'.1 hyx _ hmy))
  · have hmU : m ∈ U := List.mem_filter.2 ⟨hm, (hup m).2 (Or.inl rfl)⟩
    obtain ⟨a, b, hab⟩ := List.append_of_mem hmU
    refine ⟨D ++ a, b, by rw [hab, List.append_assoc], rfl, fun q hq hqi => ?_⟩
    have hUnd : U.Nodup := hnodup.filter _
    have hqU : q ∈ U := by rw [hab]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
    rcases (hup q).1 (List.mem_filter.1 hqU).2 with rfl | hmq
    · rw [hab] at hUnd
      exact (List.nodup_cons.1 (List.nodup_append.1 hUnd).2.1).1 hq
    · exact hmax q (List.mem_filter.1 hqU).1 hqi hmq

/-! ## Exec and alive candidates -/

theorem exec_alive {ops : List Op} (h : Hist ops) {t : Tree} (he : Exec ops t) (f : Inode) :
    ((∀ q ∈ ops, q.inode ≠ f) ∧ t f = none) ∨ Alive ops f (t f) := by
  obtain ⟨l, hp, hr, rfl⟩ := he
  rcases live_run f l State.empty with ⟨hno, he⟩ | ⟨o, hlast, he⟩
  · exact Or.inl ⟨fun q hq => hno q (hp.mem_iff.2 hq), he⟩
  · obtain ⟨a, b, hl, hi, hb'⟩ := hlast
    have ho : o ∈ l := by rw [hl]; simp
    exact Or.inr (alive_iff.2 ⟨o, hp.mem_iff.1 ho, hi,
      last_max (hist_basic h).2.2.2.1 hp hr ⟨a, b, hl, hi, hb'⟩, he.symm⟩)

theorem run_append (a b : List Op) (s : State) : run (a ++ b) s = run b (run a s) :=
  List.foldl_append ..

theorem live_last {f : Inode} {l : List Op} {o : Op} (hlast : LastOn f l o) (s : State) :
    (run l s).live f = o.effect := by
  obtain ⟨a, b, rfl, hi, hb⟩ := hlast
  rw [run_append]
  have hrun : run (o :: b) (run a s) = run b (step o (run a s)) := rfl
  rw [hrun]
  rcases live_run f b (step o (run a s)) with ⟨-, he⟩ | ⟨o', ⟨a', b', hl, hi', -⟩, -⟩
  · rw [he, live_step]; simp [hi]
  · exact absurd hi' (hb o' (by rw [hl]; simp))

/-- Every alive candidate is the result of some serial explanation. -/
theorem alive_exec {ops : List Op} (h : Hist ops) {f : Inode} {x : Option Loc}
    (ha : Alive ops f x) : ∃ t, Exec ops t ∧ t f = x := by
  obtain ⟨m, hm, rfl, hmax, rfl⟩ := alive_iff.1 ha
  obtain ⟨l, hp, hr, hlast⟩ := max_last h hm hmax
  exact ⟨_, ⟨l, hp, hr, rfl⟩, live_last hlast _⟩

/-! ## Rooted trees -/

theorem reach_head {ops : List Op} {a b : Inode} (h : Reach ops a b) :
    ∃ d n, Alive ops a (some (.inode d, n)) ∧ (d = b ∨ Reach ops d b) := by
  induction h with
  | edge ha => exact ⟨_, _, ha, Or.inl rfl⟩
  | trans _ h₂ ih₁ _ =>
    obtain ⟨d, n, ha, hd⟩ := ih₁
    refine ⟨d, n, ha, Or.inr ?_⟩
    rcases hd with rfl | hd
    · exact h₂
    · exact .trans hd h₂

theorem reach_last {ops : List Op} {a b : Inode} (h : Reach ops a b) :
    ∃ c n, Alive ops c (some (.inode b, n)) := by
  induction h with
  | edge ha => exact ⟨_, _, ha⟩
  | trans _ _ _ ih₂ => exact ih₂

theorem rooted_acyclic {ops : List Op} {t : Tree}
    (flat : ∀ f l, t f = some l ↔ Alive ops f (some l)) :
    ∀ {p : Parent}, Rooted t p → ∀ a, p = .inode a → ¬ Reach ops a a := by
  intro p hr
  induction hr with
  | root => intro a h; cases h
  | @inode f p n hf _ ih =>
    intro a ha hreach
    cases ha
    obtain ⟨d, n', hal, hd⟩ := reach_head hreach
    have hfd := (flat _ _).2 hal
    rw [hf] at hfd
    cases hfd
    rcases hd with rfl | hd
    · exact ih _ rfl hreach
    · exact ih d rfl (.trans hd (.edge hal))

theorem rooted_of {ops : List Op} {t : Tree}
    (flat : ∀ f l, t f = some l ↔ Alive ops f (some l))
    (zd : ∀ f d n, t f = some (.inode d, n) → ∃ l, t d = some l)
    (nc : ∀ f, ¬ Reach ops f f) :
    ∀ (k : Nat) (S : List Inode) (f : Inode), S.length ≤ k → (∃ l, t f = some l) →
      (∀ g, (g = f ∨ Reach ops f g) → g ∈ S) → Rooted t (.inode f)
  | k, S, f, hk, ⟨⟨p, n⟩, hl⟩, hS => by
    cases p with
    | root => exact .inode hl .root
    | inode d =>
      have hfd : Reach ops f d := .edge ((flat _ _).1 hl)
      have hfS : f ∈ S := hS f (Or.inl rfl)
      have hlen := List.length_erase_of_mem hfS
      have hpos := List.length_pos_of_mem hfS
      cases k with
      | zero => omega
      | succ k =>
        refine .inode hl (rooted_of flat zd nc k (S.erase f) d (by omega) (zd f d n hl) ?_)
        intro g hg
        have hfg : Reach ops f g := by
          rcases hg with rfl | hg
          · exact hfd
          · exact .trans hfd hg
        have hne : g ≠ f := by
          rintro rfl
          rcases hg with rfl | hg
          · exact nc _ hfd
          · exact nc _ (.trans hfd hg)
        exact (List.mem_erase_of_ne hne).2 (hS g (Or.inr hfg))

end Mochi.Tree.Proof
