import Mochi.Lines.Graggle

/-!
# Soundness of serial explanations: the tombstone invariant

The tombstone state is the shadow list: it keeps every line inserted so far,
deleted ones included. Along a schedule, the state's ids are exactly the
inserted lines, once each; a line is flagged live iff no delete of it has
run; every deleted line was inserted; and every graggle edge created so far
goes forward in `.start :: ids ++ [.stop]` (as a two-element sublist, which
survives inserts because the old state is a sublist of the new one).

No history facts are needed: `step` refuses a delete of a line that isn't
there yet, and refuses a second insert of the same id.
-/

namespace Mochi.Lines.Sound

open List

/-! ## List facts -/

theorem insertAt_eq {α} (c : α) : ∀ (k : Nat) (d : List α), insertAt c k d = d.take k ++ c :: d.drop k
  | 0, d => by simp [insertAt]
  | _ + 1, [] => by simp [insertAt]
  | k + 1, x :: d => by simp [insertAt, insertAt_eq c k d]

theorem full_nodup {S : Doc} (h : S.Nodup) : (Anchor.start :: S.map .atom ++ [Anchor.stop]).Nodup := by
  refine nodup_cons.2 ⟨?_, ?_⟩
  · simp
  · refine nodup_append.2 ⟨pairwise_map.2 (h.imp fun hne e => hne (by cases e; rfl)), by simp, ?_⟩
    intro a ha b hb e
    subst e
    simp at hb; subst hb; simp at ha

theorem idxOf_lt_of_sublist {α} [DecidableEq α] {a b : α} :
    ∀ {L : List α}, L.Nodup → [a, b] <+ L → L.idxOf a < L.idxOf b
  | [], _, h => by simp at h
  | x :: L, hn, h => by
    have hxL := (nodup_cons.1 hn).1
    cases h with
    | cons _ h =>
      have := idxOf_lt_of_sublist (nodup_cons.1 hn).2 h
      have ha : a ∈ L := h.subset (by simp)
      have hb : b ∈ L := h.subset (by simp)
      have hax : a ≠ x := fun e => hxL (e ▸ ha)
      have hbx : b ≠ x := fun e => hxL (e ▸ hb)
      rw [idxOf_cons, idxOf_cons]
      simp [beq_iff_eq, Ne.symm hax, Ne.symm hbx]
      omega
    | cons_cons _ h =>
      have hb : b ∈ L := h.subset (by simp)
      have hbx : b ≠ a := fun e => hxL (e ▸ hb)
      rw [idxOf_cons_self, idxOf_cons]
      simp [Ne.symm hbx]

theorem live_sublist : ∀ s : State, s.live <+ s.ids
  | [] => by simp [State.live, State.ids]
  | (x, b) :: s => by
    have := live_sublist s
    cases b <;> simp_all [State.live, State.ids]

theorem mem_live {s : State} {x : OpId} : x ∈ s.live ↔ (x, true) ∈ s := by
  simp [State.live]

/-! ## Unfolding `step` -/

theorem mem_step {o : Op} {s s₁ : State} (h : s₁ ∈ step o s) :
    (∃ x, o.raw = .del x ∧ x ∈ s.ids ∧ s₁ = s.map fun p => (p.1, p.2 && p.1 != x)) ∨
    (∃ u v i j k, o.raw = .ins u v ∧ o.id ∉ s.ids ∧ s.full.idxOf? u = some i ∧
      s.full.idxOf? v = some j ∧ k < j - i ∧ s₁ = insertAt (o.id, true) (i + k) s) := by
  unfold step at h
  split at h
  · rename_i u v hr
    split at h
    · simp at h
    · rename_i hc
      split at h
      · rename_i i j hi hj
        split at h
        · simp only [mem_map, mem_range] at h
          obtain ⟨k, hk, rfl⟩ := h
          exact Or.inr ⟨u, v, i, j, k, hr, by simpa using hc, hi, hj, hk, rfl⟩
        · simp at h
      · simp at h
  · rename_i x hr
    split at h
    · rename_i hc
      simp at h
      exact Or.inl ⟨x, hr, by simpa using hc, h⟩
    · simp at h

/-! ## The invariant -/

def deleted (done : List Op) (x : OpId) : Bool := done.any (fun q => q.raw == .del x)

structure Inv (done : List Op) (s : State) : Prop where
  nodup : s.ids.Nodup
  mem : ∀ x, x ∈ s.ids ↔ x ∈ inserted done
  flag : ∀ p ∈ s, p.2 = !deleted done p.1
  del : ∀ x, deleted done x = true → x ∈ s.ids
  fwd : ∀ e ∈ edges done, [e.src, e.dst] <+ s.full

theorem inv_step {done : List Op} {o : Op} {s s₁ : State} (hi : Inv done s)
    (h : s₁ ∈ step o s) : Inv (done ++ [o]) s₁ := by
  rcases mem_step h with ⟨x, hr, hx, rfl⟩ | ⟨u, v, i, j, k, hr, hc, hu, hv, hk, rfl⟩
  · have hids : State.ids (s.map fun p => (p.1, p.2 && p.1 != x)) = s.ids := by
      simp [State.ids, Function.comp_def]
    have hdel : ∀ y, deleted (done ++ [o]) y = (deleted done y || y == x) := by
      intro y
      by_cases hy : y = x
      · subst hy; simp [deleted, hr]
      · have h1 : (Raw.del x == Raw.del y) = false := by
          rw [beq_eq_false_iff_ne]; intro e; cases e; exact hy rfl
        simp [deleted, hr, h1, hy]
    refine ⟨hids ▸ hi.nodup, ?_, ?_, ?_, ?_⟩
    · intro y; rw [hids, hi.mem]; simp [inserted, hr]
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      simp only [hdel, hi.flag q hq, Bool.not_or, bne]
    · intro y hy
      rw [hids]
      rw [hdel] at hy
      rcases Bool.or_eq_true_iff.1 hy with hy | hy
      · exact hi.del y hy
      · rw [beq_iff_eq] at hy; exact hy ▸ hx
    · intro e he
      have : State.full (s.map fun p => (p.1, p.2 && p.1 != x)) = s.full := by
        simp only [State.full, hids]
      rw [this]
      simp [edges, hr] at he
      exact hi.fwd e (by simpa [edges] using he)
  · have hndel : deleted done o.id = false := by
      cases hd : deleted done o.id
      · rfl
      · exact absurd (hi.del _ hd) hc
    have hids : State.ids (insertAt (o.id, true) (i + k) s) =
        State.ids (s.take (i + k)) ++ o.id :: State.ids (s.drop (i + k)) := by
      simp [insertAt_eq, State.ids]
    have hids0 : s.ids = State.ids (s.take (i + k)) ++ State.ids (s.drop (i + k)) := by
      simp only [State.ids, ← map_append, take_append_drop]
    have hdel : ∀ y, deleted (done ++ [o]) y = deleted done y := by
      intro y; simp [deleted, hr]
    have hins : inserted (done ++ [o]) = inserted done ++ [o.id] := by
      simp [inserted, filterMap_append, hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hn := hi.nodup
      rw [hids0] at hn hc
      rw [hids, nodup_append] at ⊢
      rw [nodup_append] at hn
      refine ⟨hn.1, nodup_cons.2 ⟨fun h => hc (mem_append_right _ h), hn.2.1⟩, ?_⟩
      intro a ha b hb
      rcases mem_cons.1 hb with rfl | hb
      · exact fun e => hc (e ▸ mem_append_left _ ha)
      · exact hn.2.2 a ha b hb
    · intro y
      rw [hins, hids]
      simp only [mem_append, ← hi.mem, hids0, mem_cons, not_mem_nil, or_false]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    · intro p hp
      rw [insertAt_eq] at hp
      rw [hdel]
      rcases mem_append.1 hp with hp | hp
      · exact hi.flag p (mem_of_mem_take hp)
      · rcases mem_cons.1 hp with rfl | hp
        · simp [hndel]
        · exact hi.flag p (mem_of_mem_drop hp)
    · intro y hy
      rw [hdel] at hy
      have := hi.del y hy
      rw [hids0] at this
      rw [hids]
      simp only [mem_append, mem_cons] at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · have hsub : s <+ insertAt (o.id, true) (i + k) s := by
        rw [insertAt_eq]
        conv => lhs; rw [← take_append_drop (i + k) s]
        exact (Sublist.refl _).append ((Sublist.refl _).cons _)
      have hfull : s.full <+ State.full (insertAt (o.id, true) (i + k) s) := by
        unfold State.full State.ids
        exact (((hsub.map _).map _).append (Sublist.refl _)).cons_cons _
      intro e he
      simp only [edges, flatMap_append, mem_append] at he
      rcases he with he | he
      · exact (hi.fwd e he).trans hfull
      · simp [hr] at he
        -- the anchors sit on either side of the insertion point
        obtain ⟨hil, hiu, -⟩ := idxOf?_eq_some_iff.1 hu
        obtain ⟨hjl, hjv, -⟩ := idxOf?_eq_some_iff.1 hv
        have hfs : s.full = (.start :: (State.ids (s.take (i + k))).map .atom) ++
            ((State.ids (s.drop (i + k))).map .atom ++ [.stop]) := by
          simp only [State.full, hids0, map_append, cons_append, append_assoc]
        have hlen : (Anchor.start :: (State.ids (s.take (i + k))).map .atom).length = i + k + 1 := by
          simp only [length_cons, length_map, State.ids, length_take]
          have : i + k + 1 < s.full.length := by
            have : k < j - i := hk; omega
          simp [State.full, State.ids] at this; omega
        have huP : u ∈ Anchor.start :: (State.ids (s.take (i + k))).map .atom := by
          rw [← hiu]
          have hi' : i < (Anchor.start :: (State.ids (s.take (i + k))).map .atom).length := by omega
          have := getElem_mem hi'
          simp only [hfs, getElem_append_left hi'] at this ⊢
          exact this
        have hvQ : v ∈ (State.ids (s.drop (i + k))).map .atom ++ [Anchor.stop] := by
          rw [← hjv]
          have hj' : ¬ j < (Anchor.start :: (State.ids (s.take (i + k))).map .atom).length := by omega
          simp only [hfs, getElem_append_right (Nat.le_of_not_lt hj')]
          exact getElem_mem _
        have hfS : State.full (insertAt (o.id, true) (i + k) s) =
            (Anchor.start :: (State.ids (s.take (i + k))).map .atom) ++
              Anchor.atom o.id :: ((State.ids (s.drop (i + k))).map .atom ++ [.stop]) := by
          simp [State.full, hids]
        rcases he with rfl | rfl
        · rw [hfS]
          exact (singleton_sublist.2 huP).append (Sublist.cons_cons _ (nil_sublist _))
        · rw [hfS]
          exact (nil_sublist _).append (Sublist.cons_cons _ (singleton_sublist.2 hvQ))

theorem inv_runs : ∀ (l done : List Op) (s s' : State),
    Inv done s → s' ∈ runs l s → Inv (done ++ l) s'
  | [], done, s, s', hi, h => by
    simp [runs] at h; subst h; simpa using hi
  | o :: l, done, s, s', hi, h => by
    simp only [runs, mem_flatMap] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    simpa using inv_runs l (done ++ [o]) s₁ s' (inv_step hi h₁) h₂

/-! ## Reachability goes forward in the final state -/

theorem reach_lt {ops : List Op} {s : State} (hn : s.full.Nodup)
    (hf : ∀ e ∈ edges ops, [e.src, e.dst] <+ s.full) {a b : Anchor} (h : Reach ops a b) :
    s.full.idxOf a < s.full.idxOf b := by
  induction h with
  | edge he => exact idxOf_lt_of_sublist hn (hf _ he)
  | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂

/-! ## Soundness -/

/-- Every serial result lists exactly the live lines, once each, and no
graggle path runs backwards in it or from a live line to itself. Holds for
any ops, well-formed history or not. -/
theorem exec_sound_parts {ops : List Op} {d : Doc} (he : Exec ops d) :
    d.Nodup ∧ (∀ x, x ∈ d ↔ x ∈ inserted ops ∧ ∀ o ∈ ops, o.raw ≠ .del x) ∧
    d.Pairwise (fun a b => ¬ Reach ops (.atom b) (.atom a)) ∧
    (∀ x ∈ d, ¬ Reach ops (.atom x) (.atom x)) := by
  obtain ⟨l, hp, -, s, hs, rfl⟩ := he
  have hi0 : Inv [] [] :=
    ⟨nodup_nil, by simp [State.ids, inserted], by simp, by simp [deleted], by simp [edges]⟩
  have hi : Inv l s := by simpa using inv_runs l [] [] s hi0 hs
  have hfwd : ∀ e ∈ edges ops, [e.src, e.dst] <+ s.full :=
    fun e he' => hi.fwd e ((hp.flatMap_right _).mem_iff.2 he')
  have hn : s.full.Nodup := full_nodup hi.nodup
  have hlt : ∀ {a b}, Reach ops a b → s.full.idxOf a < s.full.idxOf b :=
    reach_lt hn hfwd
  refine ⟨hi.nodup.sublist (live_sublist s), ?_, ?_, ?_⟩
  · intro x
    rw [mem_live]
    have hdel : deleted l x = false ↔ ∀ o ∈ ops, o.raw ≠ .del x := by
      simp [deleted, hp.mem_iff]
    have hins : x ∈ inserted l ↔ x ∈ inserted ops := by
      unfold inserted; exact (hp.filterMap _).mem_iff
    rw [← hdel, ← hins, ← hi.mem]
    constructor
    · intro hx
      refine ⟨mem_map.2 ⟨_, hx, rfl⟩, ?_⟩
      have := hi.flag _ hx
      simpa using this.symm
    · rintro ⟨hx, hd⟩
      obtain ⟨p, hp', rfl⟩ := mem_map.1 hx
      have := hi.flag p hp'
      rw [hd] at this
      have hp2 : p = (p.1, true) := by
        cases p; simp only [Bool.not_false] at this; subst this; rfl
      exact hp2 ▸ hp'
  · refine pairwise_iff_forall_sublist.2 fun {a b} hab hba => ?_
    have hS : [a, b] <+ s.ids := hab.trans (live_sublist s)
    have hF : [Anchor.atom a, .atom b] <+ s.full := by
      unfold State.full
      exact ((hS.map Anchor.atom).trans (sublist_append_left _ _)).cons _
    have := idxOf_lt_of_sublist hn hF
    have := hlt hba
    omega
  · intro x _ hxx
    exact Nat.lt_irrefl _ (hlt hxx)

end Mochi.Lines.Sound
