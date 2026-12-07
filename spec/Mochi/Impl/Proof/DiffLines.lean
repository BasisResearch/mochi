import Mochi.Lines.Lemmas

/-!
# Proof of `diffLines_correct`

**Sequential extension.** On a well-formed history `V` denoting `d`, an op
with a fresh id that saw exactly `V` and makes sense on `d` extends `V` to a
well-formed history denoting the serial result: `o` must be last in any
hb-respecting schedule, the prefix is a schedule of `V` (so its live
projection is `d`), and every placement strictly between two lines adjacent
in `d` gives the same live projection (`ext_spec`). Iterating gives
`chain_spec`.

**The diff.** Deletes walk the old document; inserts walk the new one, the
current document always being the new lines so far followed by the kept lines
still to come (`del_chain`, `ins_chain`). The generic statement
`diff_generic` takes the two functions through their defining equations, so
that `Workspace.lean` (which defines them) only instantiates it.
-/

namespace Mochi.Impl.DiffProof

open Mochi.Lines

/-! ## Pure list facts -/

theorem mid_cancel {α} {x : α} {A₁ A₂ B₁ B₂ : List α} (h₁ : x ∉ A₁) (h₂ : x ∉ A₂)
    (h : A₁ ++ x :: B₁ = A₂ ++ x :: B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  rcases List.append_eq_append_iff.1 h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · cases c with
    | nil => simp at hc; exact ⟨by simp, hc⟩
    | cons c₀ c' =>
      simp at hc; obtain ⟨rfl, -⟩ := hc
      exact absurd (by simp) h₂
  · cases c with
    | nil => simp at hc; exact ⟨by simp, hc.symm⟩
    | cons c₀ c' =>
      simp at hc; obtain ⟨rfl, -⟩ := hc
      exact absurd (by simp) h₁

/-- Splitting a duplicate-free list `P ++ S` as `A ++ B`: if `A` holds the last
element of `P` and `B` the first of `S`, the split is the same. -/
theorem split_eq {α} {P S A B : List α} (h : A ++ B = P ++ S) (hn : (P ++ S).Nodup)
    (hA : ∀ z, P.getLast? = some z → z ∈ A) (hB : ∀ w, S.head? = some w → w ∈ B) :
    A = P ∧ B = S := by
  rcases List.append_eq_append_iff.1 h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · rcases List.eq_nil_or_concat c with rfl | ⟨c, z, rfl⟩
    · simp at hc ⊢; exact hc
    · exfalso
      have hz := hA z (by simp)
      rw [List.append_assoc] at hn
      have := (List.nodup_append.1 hn).2.2 z hz z (by simp)
      exact this rfl
  · cases c with
    | nil => simp at hc ⊢; exact hc.symm
    | cons w c' =>
      exfalso
      have hw := hB w (by simp [hc])
      rw [hc] at hn
      have := (List.nodup_append.1 (List.nodup_append.1 hn).2.1).2.2 w (by simp) w hw
      exact this rfl

theorem filter_mid {x : OpId} {p s : List OpId} (hn : (p ++ x :: s).Nodup) :
    (p ++ x :: s).filter (· != x) = p ++ s := by
  have hp : x ∉ p := fun h => (List.nodup_append.1 hn).2.2 x h x (by simp) rfl
  have hs : x ∉ s := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1
  rw [List.filter_append, List.filter_cons]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [List.filter_eq_self.2, List.filter_eq_self.2]
  · intro a ha; simp; rintro rfl; exact hs ha
  · intro a ha; simp; rintro rfl; exact hp ha

/-! ## States -/

theorem live_append (a b : State) : (a ++ b).live = a.live ++ b.live := by
  simp [State.live, List.filterMap_append]

theorem live_cons_true (x : OpId) (b : State) : State.live ((x, true) :: b) = x :: b.live := by
  simp [State.live]

theorem live_del (x : OpId) : ∀ t : State,
    State.live (t.map fun q => (q.1, q.2 && q.1 != x)) = t.live.filter (· != x)
  | [] => rfl
  | (y, b) :: t => by
    have ih := live_del x t
    cases b <;> by_cases hy : y = x <;> simp_all [State.live]

theorem live_sub_ids {t : State} {z : OpId} (h : z ∈ t.live) : z ∈ t.ids :=
  (Sound.live_sublist t).subset h

theorem mem_take_live {t : State} (hn : t.ids.Nodup) {z : OpId} (hz : z ∈ t.live) {i m : Nat}
    (hi : t.full.idxOf? (.atom z) = some i) (him : i ≤ m) : z ∈ State.live (t.take m) := by
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem (Sound.mem_live.1 hz)
  rw [Proof.ids_mid, List.nodup_append] at hn
  have hzX : z ∉ State.ids X := fun h => hn.2.2 z h z (by simp) rfl
  rw [Proof.full_mid, SwapProof.idxOf?_append_of_not_mem (by simpa using hzX)] at hi
  simp [State.ids, List.idxOf?_cons] at hi
  rw [List.take_append, live_append]
  apply List.mem_append_right
  obtain ⟨k, hk⟩ : ∃ k, m - X.length = k + 1 := ⟨m - X.length - 1, by omega⟩
  rw [hk, List.take_succ_cons, live_cons_true]
  exact List.mem_cons_self ..

theorem mem_drop_live {t : State} (hn : t.ids.Nodup) {z : OpId} (hz : z ∈ t.live) {j m : Nat}
    (hj : t.full.idxOf? (.atom z) = some j) (hmj : m < j) : z ∈ State.live (t.drop m) := by
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem (Sound.mem_live.1 hz)
  rw [Proof.ids_mid, List.nodup_append] at hn
  have hzX : z ∉ State.ids X := fun h => hn.2.2 z h z (by simp) rfl
  rw [Proof.full_mid, SwapProof.idxOf?_append_of_not_mem (by simpa using hzX)] at hj
  simp [State.ids, List.idxOf?_cons] at hj
  rw [List.drop_append_of_le_length (by omega), live_append, live_cons_true]
  simp

/-! ## One serial step -/

/-- Up-context: the last line of `p`, or the start. -/
def upA (p : List OpId) : Anchor := match p.getLast? with | some z => .atom z | none => .start

/-- Down-context: the first line of `s`, or the end. -/
def downA (s : List OpId) : Anchor := match s.head? with | some z => .atom z | none => .stop

/-- `o` takes document `d` to `d'` serially: a delete removes its line, an
insert goes between two adjacent lines (its context). -/
def Step1 (o : Op) (d d' : Doc) : Prop :=
  (∃ x p s, o.raw = .del x ∧ d = p ++ x :: s ∧ d' = p ++ s) ∨
  (∃ p s, o.raw = .ins (upA p) (downA s) ∧ d = p ++ s ∧ d' = p ++ o.id :: s)

theorem getLast_upA (p : List OpId) : (Anchor.start :: p.map .atom).getLast? = some (upA p) := by
  rcases List.eq_nil_or_concat p with rfl | ⟨L, z, rfl⟩
  · rfl
  · simp [upA, List.getLast?_cons]

theorem validOn_of_step1 {o : Op} {d d' : Doc} (h : Step1 o d d') : ValidOn o d := by
  rcases h with ⟨x, p, s, hr, rfl, -⟩ | ⟨p, s, hr, rfl, -⟩
  · unfold ValidOn; rw [hr]; simp
  · unfold ValidOn; rw [hr]
    have hf : full (p ++ s) = (Anchor.start :: p.map .atom) ++ (s.map .atom ++ [.stop]) := by
      simp [full]
    refine ⟨p.length, ?_, ?_⟩
    · rw [hf, List.getElem?_append_left (by simp)]
      have := getLast_upA p
      rw [List.getLast?_eq_getElem?] at this
      simpa using this
    · rw [hf, List.getElem?_append_right (by simp)]
      cases s <;> simp [downA]

/-! ## Schedules -/

theorem respects_append_left : ∀ {l₁ l₂ : List Op}, respects (l₁ ++ l₂) = true → respects l₁ = true
  | [], _, _ => rfl
  | o :: l₁, l₂, h => by
    simp only [List.cons_append, respects, Bool.and_eq_true, List.all_append] at h ⊢
    exact ⟨h.1.1, respects_append_left h.2⟩

theorem respects_append_right : ∀ {l₁ l₂ : List Op}, respects (l₁ ++ l₂) = true → respects l₂ = true
  | [], _, h => h
  | o :: l₁, l₂, h => by
    simp only [List.cons_append, respects, Bool.and_eq_true] at h
    exact respects_append_right h.2

theorem respects_snoc {o : Op} : ∀ {l : List Op}, respects l = true → (∀ p ∈ l, o.id ∉ p.past) →
    respects (l ++ [o]) = true
  | [], _, _ => rfl
  | p :: l, h, ho => by
    simp only [List.cons_append, respects, Bool.and_eq_true, List.all_append] at h ⊢
    refine ⟨⟨h.1, ?_⟩, respects_snoc h.2 (fun q hq => ho q (List.mem_cons_of_mem _ hq))⟩
    have := ho p (List.mem_cons_self ..)
    simp [hb, this]

theorem runs_snoc_inv {o : Op} : ∀ {l : List Op} {s t' : State}, t' ∈ runs (l ++ [o]) s →
    ∃ t ∈ runs l s, t' ∈ step o t
  | [], s, t', h => by
    simp [runs] at h
    exact ⟨s, by simp [runs], h⟩
  | p :: l, s, t', h => by
    simp only [List.cons_append, runs, List.mem_flatMap] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    obtain ⟨t, ht, ht'⟩ := runs_snoc_inv h₂
    exact ⟨t, List.mem_flatMap.2 ⟨s₁, h₁, ht⟩, ht'⟩

theorem inv_of_runs {l : List Op} {t : State} (h : t ∈ runs l []) : Sound.Inv l t := by
  have hi0 : Sound.Inv [] [] :=
    ⟨List.nodup_nil, by simp [State.ids, inserted], by simp, by simp [Sound.deleted], by simp [edges]⟩
  simpa using Sound.inv_runs l [] [] t hi0 h

/-! ## The live projection after one step -/

theorem post_live {o : Op} {t st : State} {d d' : Doc} (hn : t.ids.Nodup) (hl : t.live = d)
    (hs : Step1 o d d') (hst : st ∈ step o t) : st.live = d' := by
  have hdn : d.Nodup := hl ▸ hn.sublist (Sound.live_sublist t)
  rcases Sound.mem_step hst with ⟨x', hr', -, rfl⟩ | ⟨u, v, i, j, k, hr', -, hu, hv, hk, rfl⟩
  · rcases hs with ⟨x, p, s, hr, rfl, rfl⟩ | ⟨p, s, hr, -, -⟩
    · rw [hr] at hr'; cases hr'
      rw [live_del, hl, filter_mid hdn]
    · rw [hr] at hr'; cases hr'
  · rcases hs with ⟨x, p, s, hr, -, -⟩ | ⟨p, s, hr, rfl, rfl⟩
    · rw [hr] at hr'; cases hr'
    rw [hr] at hr'; cases hr'
    rw [Sound.insertAt_eq, live_append, live_cons_true]
    have hsplit := split_eq (A := State.live (t.take (i + k))) (B := State.live (t.drop (i + k)))
      (by rw [← live_append, List.take_append_drop, hl]) hdn ?_ ?_
    · rw [hsplit.1, hsplit.2]
    · intro z hz
      have hzu : upA p = .atom z := by simp [upA, hz]
      rw [hzu] at hu
      refine mem_take_live hn ?_ hu (by omega)
      rw [hl]; exact List.mem_append_left _ (List.mem_of_getLast? hz)
    · intro w hw
      have hwv : downA s = .atom w := by simp [downA, hw]
      rw [hwv] at hv
      refine mem_drop_live hn ?_ hv (by omega)
      rw [hl]; exact List.mem_append_right _ (List.mem_of_mem_head? hw)

theorem exists_post {o : Op} {t : State} {d d' : Doc} (hn : t.ids.Nodup) (hl : t.live = d)
    (hs : Step1 o d d') (hc : o.id ∉ t.ids) : ∃ st ∈ step o t, st.live = d' := by
  have hdn : d.Nodup := hl ▸ hn.sublist (Sound.live_sublist t)
  suffices h : ∃ st, st ∈ step o t from
    let ⟨st, hst⟩ := h; ⟨st, hst, post_live hn hl hs hst⟩
  rcases hs with ⟨x, p, s, hr, rfl, -⟩ | ⟨p, s, hr, rfl, -⟩
  · refine ⟨_, Proof.step_del_mem hr (live_sub_ids (t := t) ?_)⟩
    rw [hl]; simp
  · have hsplit : ∃ a b : State, t = a ++ b ∧ upA p ∈ .start :: a.ids.map .atom ∧
        downA s ∈ b.ids.map .atom ++ [.stop] := by
      rcases hz : p.getLast? with _ | z
      · refine ⟨[], t, rfl, by simp [upA, hz], ?_⟩
        rcases hw : s.head? with _ | w
        · simp [downA, hw]
        · have : w ∈ t.live := by rw [hl]; exact List.mem_append_right _ (List.mem_of_mem_head? hw)
          simp [downA, hw, live_sub_ids this]
      · have hzt : z ∈ t.live := by rw [hl]; exact List.mem_append_left _ (List.mem_of_getLast? hz)
        obtain ⟨X, Y, rfl⟩ := List.append_of_mem (Sound.mem_live.1 hzt)
        refine ⟨X ++ [(z, true)], Y, by simp, by simp [upA, hz, State.ids], ?_⟩
        rcases hw : s.head? with _ | w
        · simp [downA, hw]
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' ++ [z] := by
            rcases List.eq_nil_or_concat p with rfl | ⟨L, b, rfl⟩
            · simp at hz
            · simp at hz; exact ⟨L, by rw [hz]; simp⟩
          obtain ⟨s', rfl⟩ : ∃ s', s = w :: s' := by
            cases s with
            | nil => simp at hw
            | cons a s' => simp at hw; exact ⟨s', by rw [hw]⟩
          have hnd := hn
          rw [Proof.ids_mid, List.nodup_append] at hnd
          have hzX : z ∉ State.live X := fun h => hnd.2.2 z (live_sub_ids h) z (by simp) rfl
          have hzp : z ∉ p' := fun h => (List.nodup_append.1 hdn).1 |> fun hn' =>
            (List.nodup_append.1 hn').2.2 z h z (by simp) rfl
          rw [live_append, live_cons_true, List.append_assoc, List.singleton_append] at hl
          have := (mid_cancel hzX hzp hl).2
          have hwY : w ∈ State.live Y := by rw [this]; simp
          simp [downA, live_sub_ids hwY]
    obtain ⟨a, b, rfl, hua, hvb⟩ := hsplit
    exact ⟨_, Proof.step_ins_mem hr hc hn hua hvb⟩

/-! ## Sequential extension -/

/-- An op with a fresh id that saw exactly `V` and steps `d` to `d'` extends a
well-formed history denoting `d` to one denoting `d'`. -/
theorem ext_spec {V : List Op} (hV : Hist V) {d : Doc} (hd : SpecDenotes V d) {o : Op}
    (hfresh : o.id ∉ V.map (·.id)) (hpast : ∀ i, i ∈ o.past ↔ i ∈ V.map (·.id)) {d' : Doc}
    (hs : Step1 o d d') : Hist (V ++ [o]) ∧ SpecDenotes (V ++ [o]) d' := by
  obtain ⟨-, hpV, -, -⟩ := Proof.hist_basic hV
  have hfilter : V.filter (fun p => o.past.contains p.id) = V :=
    List.filter_eq_self.2 fun p hp => List.contains_iff_mem.2 ((hpast _).2 (List.mem_map_of_mem hp))
  refine ⟨Hist.snoc hV hfresh (fun i hi => (hpast i).1 hi)
    (fun p hp _ i hi => (hpast i).2 (hpV p hp i hi)) (by rw [hfilter]; exact hd) (validOn_of_step1 hs), ?_⟩
  obtain ⟨hz, ⟨l, hperm, hresp, t, ht, htl⟩, huniq⟩ := hd
  obtain ⟨-, hlive, -, -⟩ := Sound.exec_sound_parts ⟨l, hperm, hresp, t, ht, htl⟩
  have hseen : ∀ p ∈ V, o.id ∉ p.past := fun p hp hi => hfresh (hpV p hp _ hi)
  refine ⟨?_, ?_, ?_⟩
  · -- no deletion conflict
    cases hzz : zombie (V ++ [o])
    · rfl
    exfalso
    obtain ⟨x, ⟨q, hq, hqr⟩, p, hp, u, hpr, hn⟩ := Proof.zombie_true.1 hzz
    have hn' : ¬ ∃ q ∈ V, q.raw = .del x ∧ p.id ∈ q.past :=
      fun ⟨q, hq, h⟩ => hn ⟨q, List.mem_append_left _ hq, h⟩
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hq with hq | hq
      · rw [Proof.zombie_true.2 ⟨x, ⟨q, hq, hqr⟩, p, hp, u, hpr, hn'⟩] at hz; cases hz
      · rw [List.mem_singleton.1 hq] at hqr
        exact hn ⟨o, by simp, hqr, (hpast _).2 (List.mem_map_of_mem hp)⟩
    · rw [List.mem_singleton.1 hp] at hpr
      rcases hs with ⟨y, -, -, hr, -, -⟩ | ⟨p', s, hr, rfl, -⟩
      · rw [hr] at hpr; cases hpr
      rw [hr] at hpr; obtain ⟨-, hds⟩ := Raw.ins.inj hpr
      rcases hw : s.head? with _ | w
      · rw [downA, hw] at hds; cases hds
      rw [downA, hw] at hds; simp only [Anchor.atom.injEq] at hds; subst hds
      have hxd : w ∈ t.live := by rw [htl]; exact List.mem_append_right _ (List.mem_of_mem_head? hw)
      rw [htl] at hxd
      rcases List.mem_append.1 hq with hq | hq
      · exact ((hlive w).1 hxd).2 q hq hqr
      · rw [List.mem_singleton.1 hq, hr] at hqr; cases hqr
  · -- the schedule of `V`, then `o`
    have hi := inv_of_runs ht
    have hc : o.id ∉ t.ids := by
      intro h
      obtain ⟨p, hp, hid, -⟩ := Proof.mem_inserted.1 (((hi.mem _).1 h))
      exact hfresh (hid ▸ List.mem_map_of_mem (hperm.subset hp))
    obtain ⟨st, hst, hstl⟩ := exists_post hi.nodup htl hs hc
    exact ⟨l ++ [o], hperm.append_right _,
      respects_snoc hresp (fun p hp => hseen p (hperm.subset hp)), st, Proof.runs_snoc ht hst, hstl⟩
  · -- every schedule ends with `o`
    rintro d'' ⟨l', hp', hr', st, hst, rfl⟩
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem (hp'.symm.subset (by simp : o ∈ V ++ [o]))
    have hL : (L₁ ++ L₂).Perm V :=
      (List.perm_middle.symm.trans (hp'.trans (List.perm_append_singleton o V))).cons_inv
    cases L₂ with
    | cons q L₂ =>
      exfalso
      have h := respects_append_right hr'
      simp only [respects, Bool.and_eq_true, List.all_eq_true] at h
      have := h.1 q (List.mem_cons_self ..)
      have hq : q ∈ V := hL.subset (by simp)
      simp [hb, (hpast _).2 (List.mem_map_of_mem hq)] at this
    | nil =>
      simp only [List.append_nil] at hL
      obtain ⟨t₁, ht₁, hst₁⟩ := runs_snoc_inv hst
      have hd₁ := huniq _ ⟨L₁, hL, respects_append_left hr', t₁, ht₁, rfl⟩
      exact post_live (inv_of_runs ht₁).nodup hd₁ hs hst₁

/-! ## Chains of serial steps -/

/-- `L` extends `V` one serial step at a time, taking `d` to `d'`; each op has
a fresh id and saw exactly the ops before it. -/
inductive Chain : List Op → Doc → List Op → Doc → Prop
  | nil {V d} : Chain V d [] d
  | cons {V d o d₁ L d₂} : o.id ∉ V.map (·.id) → (∀ i, i ∈ o.past ↔ i ∈ V.map (·.id)) →
      Step1 o d d₁ → Chain (V ++ [o]) d₁ L d₂ → Chain V d (o :: L) d₂

theorem chain_spec {V L : List Op} {d d' : Doc} (hc : Chain V d L d') (hV : Hist V)
    (hd : SpecDenotes V d) : Hist (V ++ L) ∧ SpecDenotes (V ++ L) d' := by
  induction hc with
  | nil => simpa using ⟨hV, hd⟩
  | cons hf hp hs _ ih =>
    obtain ⟨h₁, h₂⟩ := ext_spec hV hd hf hp hs
    simpa using ih h₁ h₂

theorem chain_append {V L₁ L₂ : List Op} {d d₁ d₂ : Doc} (h₁ : Chain V d L₁ d₁)
    (h₂ : Chain (V ++ L₁) d₁ L₂ d₂) : Chain V d (L₁ ++ L₂) d₂ := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hf hp hs _ ih => exact Chain.cons hf hp hs (ih (by simpa using h₂))

/-! ## Deletes -/

theorem range'_cons {n m : Nat} (h : n + 1 ≤ m) : n :: List.range' (n + 1) (m - (n + 1)) = List.range' n (m - n) := by
  rw [show m - n = (m - (n + 1)) + 1 by omega, List.range'_succ]

/-- The deletes of the lines of `xs` not kept, as a chain: the document is the
part already walked (filtered) followed by `xs`. -/
theorem del_chain (keep : OpId → Bool) (f : List OpId → List Nat → Nat → List Op × List Nat × Nat)
    (hnil : ∀ past n, f [] past n = ([], past, n))
    (hcons : ∀ x xs past n, f (x :: xs) past n = if keep x then f xs past n else
      ((⟨n, .del x, past⟩ : Op) :: (f xs (past ++ [n]) (n + 1)).1, (f xs (past ++ [n]) (n + 1)).2)) :
    ∀ (xs : List OpId) (past : List Nat) (n : Nat) (W : List Op) (Pf : List OpId),
      (∀ i, i ∈ past ↔ i ∈ W.map (·.id)) → (∀ o ∈ W, o.id < n) →
      Chain W (Pf ++ xs) (f xs past n).1 (Pf ++ xs.filter keep) ∧
      (f xs past n).1.map (·.id) = List.range' n ((f xs past n).2.2 - n) ∧ n ≤ (f xs past n).2.2 ∧
      (f xs past n).2.1 = past ++ (f xs past n).1.map (·.id)
  | [], past, n, W, Pf, _, _ => by simp [hnil, Chain.nil]
  | x :: xs, past, n, W, Pf, hp, hW => by
    rw [hcons]
    by_cases hk : keep x = true
    · simp only [hk, ite_true]
      obtain ⟨h1, h2, h3, h4⟩ := del_chain keep f hnil hcons xs past n W (Pf ++ [x]) hp hW
      refine ⟨?_, h2, h3, h4⟩
      simpa [List.filter_cons, hk] using h1
    · simp only [hk, Bool.false_eq_true, ite_false]
      let o : Op := ⟨n, .del x, past⟩
      have hp' : ∀ i, i ∈ past ++ [n] ↔ i ∈ (W ++ [o]).map (·.id) := by
        intro i; simp [hp, o]
      have hW' : ∀ q ∈ W ++ [o], q.id < n + 1 := by
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact Nat.lt_succ_of_lt (hW q hq)
        · rw [List.mem_singleton.1 hq]; exact Nat.lt_succ_self n
      obtain ⟨h1, h2, h3, h4⟩ := del_chain keep f hnil hcons xs (past ++ [n]) (n + 1) (W ++ [o]) Pf hp' hW'
      refine ⟨?_, ?_, by omega, ?_⟩
      · refine Chain.cons (fun h => ?_) hp (Or.inl ⟨x, Pf, xs, rfl, rfl, rfl⟩) ?_
        · obtain ⟨q, hq, e⟩ := List.mem_map.1 h
          have := hW q hq; have e2 : q.id = n := e; rw [e2] at this; exact Nat.lt_irrefl n this
        · simpa [List.filter_cons, hk] using h1
      · simp only [List.map_cons, h2]
        exact range'_cons h3
      · simp [h4]

/-! ## Inserts -/

theorem findSome_id {α} : ∀ l : List (Option α), l.findSome? id = (l.filterMap id).head?
  | [] => rfl
  | none :: l => by rw [List.findSome?_cons, List.filterMap_cons]; exact findSome_id l
  | some a :: l => by simp

theorem drop_of_getElem? {α} {l : List α} {j : Nat} {a : α} (h : l[j]? = some a) :
    l.drop j = a :: l.drop (j + 1) := by
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons hj, e]

theorem rest_skip {km : List (Option OpId)} {j : Nat} (h : ∀ x, km[j]? ≠ some (some x)) :
    (km.drop j).filterMap id = (km.drop (j + 1)).filterMap id := by
  rcases e : km[j]? with _ | a
  · have : km.length ≤ j := List.getElem?_eq_none_iff.1 e
    rw [List.drop_eq_nil_of_le this, List.drop_eq_nil_of_le (by omega)]
  · rcases a with _ | x
    · rw [drop_of_getElem? e]; rfl
    · exact absurd e (h x)

/-- The inserts, as a chain: the document is the new lines so far (`doc`)
followed by the kept lines still to come. -/
theorem ins_chain {β} (km : List (Option OpId))
    (f : Nat → List β → List OpId → List Nat → Nat → List Op × List (Nat × β) × Nat)
    (hnil : ∀ j doc past n, f j [] doc past n = ([], [], n))
    (hkeep : ∀ j y ys doc past n x, km[j]? = some (some x) →
      f j (y :: ys) doc past n = f (j + 1) ys (doc ++ [x]) past n)
    (hins : ∀ j y ys doc past n, (∀ x, km[j]? ≠ some (some x)) → f j (y :: ys) doc past n =
      ((⟨n, .ins (upA doc) (downA ((km.drop (j + 1)).filterMap id)), past⟩ : Op) ::
          (f (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).1,
        (n, y) :: (f (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).2.1,
        (f (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).2.2)) :
    ∀ (ys : List β) (j : Nat) (doc : List OpId) (past : List Nat) (n : Nat) (W : List Op),
      (∀ i, i ∈ past ↔ i ∈ W.map (·.id)) → (∀ o ∈ W, o.id < n) →
      (∃ E, Chain W (doc ++ (km.drop j).filterMap id) (f j ys doc past n).1
          (doc ++ E ++ (km.drop (j + ys.length)).filterMap id) ∧
        ∀ look : OpId → Option β, (∀ q ∈ (f j ys doc past n).2.1, look q.1 = some q.2) →
          (∀ k x, km[j + k]? = some (some x) → look x = ys[k]?) → E.mapM look = some ys) ∧
      (f j ys doc past n).1.map (·.id) = List.range' n ((f j ys doc past n).2.2 - n) ∧
      (f j ys doc past n).2.1.map (·.1) = (f j ys doc past n).1.map (·.id) ∧
      n ≤ (f j ys doc past n).2.2
  | [], j, doc, past, n, W, _, _ => by
    simp only [hnil]
    exact ⟨⟨[], by simpa using Chain.nil, fun _ _ _ => rfl⟩, by simp, rfl, Nat.le_refl _⟩
  | y :: ys, j, doc, past, n, W, hp, hW => by
    by_cases hk : ∃ x, km[j]? = some (some x)
    · obtain ⟨x, hx⟩ := hk
      rw [hkeep j y ys doc past n x hx]
      obtain ⟨⟨E, hE, hlook⟩, h2, h3, h4⟩ := ins_chain km f hnil hkeep hins ys (j + 1) (doc ++ [x]) past n W hp hW
      refine ⟨⟨x :: E, ?_, ?_⟩, h2, h3, h4⟩
      · rw [drop_of_getElem? hx]
        simpa [Nat.add_assoc, Nat.add_comm 1] using hE
      · intro look ht hkm
        have hx' : look x = some y := by simpa using hkm 0 x (by simpa using hx)
        have := hlook look ht (fun k z hz => by
          simpa using hkm (k + 1) z (by rw [← hz]; congr 1; omega))
        simp [hx', this]
    · have hk' : ∀ x, km[j]? ≠ some (some x) := fun x h => hk ⟨x, h⟩
      rw [hins j y ys doc past n hk']
      let o : Op := ⟨n, .ins (upA doc) (downA ((km.drop (j + 1)).filterMap id)), past⟩
      have hp' : ∀ i, i ∈ past ++ [n] ↔ i ∈ (W ++ [o]).map (·.id) := by
        intro i; simp [hp, o]
      have hW' : ∀ q ∈ W ++ [o], q.id < n + 1 := by
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact Nat.lt_succ_of_lt (hW q hq)
        · rw [List.mem_singleton.1 hq]; exact Nat.lt_succ_self n
      obtain ⟨⟨E, hE, hlook⟩, h2, h3, h4⟩ :=
        ins_chain km f hnil hkeep hins ys (j + 1) (doc ++ [n]) (past ++ [n]) (n + 1) (W ++ [o]) hp' hW'
      refine ⟨⟨n :: E, ?_, ?_⟩, ?_, ?_, Nat.le_of_succ_le h4⟩
      · rw [rest_skip hk']
        refine Chain.cons (fun h => ?_) hp (Or.inr ⟨doc, _, rfl, rfl, rfl⟩) ?_
        · obtain ⟨q, hq, e⟩ := List.mem_map.1 h
          have := hW q hq; have e2 : q.id = n := e; rw [e2] at this; exact Nat.lt_irrefl n this
        · simpa [Nat.add_assoc, Nat.add_comm 1] using hE
      · intro look ht hkm
        have hn : look n = some y := ht (n, y) (List.mem_cons_self ..)
        have := hlook look (fun q hq => ht q (List.mem_cons_of_mem _ hq)) (fun k z hz => by
          simpa using hkm (k + 1) z (by rw [← hz]; congr 1; omega))
        simp [hn, this]
      · simp only [List.map_cons, h2]
        exact range'_cons h4
      · simp [h3]

/-! ## Kept lines -/

/-- The kept lines listed along the new document are the kept lines listed
along the pairs. -/
theorem keep_filterMap {α} (g : Nat × Nat → Option α) : ∀ (m s : Nat) (pairs : List (Nat × Nat)),
    pairs.Pairwise (fun p q => p.2 < q.2) → (∀ p ∈ pairs, s ≤ p.2 ∧ p.2 < s + m) →
    ((List.range' s m).map fun j => (pairs.find? (·.2 == j)).bind g).filterMap id = pairs.filterMap g
  | 0, s, [], _, _ => rfl
  | 0, s, q :: _, _, hb => by have := hb q (List.mem_cons_self ..); omega
  | m + 1, s, [], _, _ => by simp
  | m + 1, s, q :: rest, hP, hb => by
    rw [List.range'_succ, List.map_cons, List.filterMap_cons]
    have hr := List.pairwise_cons.1 hP
    by_cases hq : q.2 = s
    · have hf : (q :: rest).find? (·.2 == s) = some q := by simp [hq]
      have hcongr : (List.range' (s + 1) m).map (fun j => ((q :: rest).find? (·.2 == j)).bind g) =
          (List.range' (s + 1) m).map (fun j => (rest.find? (·.2 == j)).bind g) := by
        apply List.map_congr_left
        intro j hj
        have := List.mem_range'_1.1 hj
        have hne : (q.2 == j) = false := by simp; omega
        simp [hne]
      rw [hf, hcongr, keep_filterMap g m (s + 1) rest hr.2 (fun p hp => by
        have := hr.1 p hp; have := hb p (List.mem_cons_of_mem _ hp); omega)]
      simp [List.filterMap_cons]
    · have hf : (q :: rest).find? (·.2 == s) = none := by
        rw [List.find?_eq_none]
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · simpa using hq
        · have := hr.1 p hp; have := hb q (List.mem_cons_self ..); simp; omega
      rw [hf]
      simp only [Option.bind_none, id]
      exact keep_filterMap g m (s + 1) (q :: rest) hP (fun p hp => by
        have := hb p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · omega
        · have := hr.1 p hp'; have := hb q (List.mem_cons_self ..); omega)

theorem filter_contains_sublist {L k : List Nat} (hn : L.Nodup) (hs : List.Sublist k L) :
    L.filter (fun x => k.contains x) = k := by
  induction hs with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    have ha : a ∉ l₁ := fun h' => (List.nodup_cons.1 hn).1 (h.subset h')
    rw [List.filter_cons]
    simp only [List.contains_iff_mem, ha]
    exact ih (List.nodup_cons.1 hn).2
  | @cons_cons l₁ l₂ a h ih =>
    have ha : a ∉ l₂ := (List.nodup_cons.1 hn).1
    rw [List.filter_cons]
    simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ite_true]
    congr 1
    refine Eq.trans (List.filter_congr fun x hx => ?_) (ih (List.nodup_cons.1 hn).2)
    have : (x == a) = false := by simp; rintro rfl; exact ha hx
    simp [this]

theorem filterMap_shift {α} (x : α) (L : List α) : ∀ is : List Nat, (∀ i ∈ is, 0 < i) →
    is.filterMap (fun i => (x :: L)[i]?) = (is.map (· - 1)).filterMap (fun i => L[i]?)
  | [], _ => rfl
  | i :: is, h => by
    have hi := h i (List.mem_cons_self ..)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [List.filterMap_cons, List.map_cons, List.getElem?_cons_succ, Nat.add_sub_cancel]
    rw [filterMap_shift x L is (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem idx_sublist {α} : ∀ (L : List α) (is : List Nat), is.Pairwise (· < ·) →
    List.Sublist (is.filterMap (fun i => L[i]?)) L
  | [], is, _ => by simp
  | x :: L, [], _ => by simp
  | x :: L, i :: is, hP => by
    have hr := List.pairwise_cons.1 hP
    have hpos : ∀ j ∈ is, 0 < j := fun j hj => by have := hr.1 j hj; omega
    have hP' : (is.map (· - 1)).Pairwise (· < ·) :=
      List.pairwise_map.2 (hr.2.imp_of_mem fun ha _ hab => by have := hpos _ ha; omega)
    by_cases hi : i = 0
    · subst hi
      rw [List.filterMap_cons]
      simp only [List.getElem?_cons_zero]
      rw [filterMap_shift x L is hpos]
      exact (idx_sublist L _ hP').cons_cons x
    · have hpos' : ∀ j ∈ i :: is, 0 < j := by
        intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · omega
        · exact hpos j hj
      rw [filterMap_shift x L (i :: is) hpos']
      have hP'' : ((i :: is).map (· - 1)).Pairwise (· < ·) :=
        List.pairwise_map.2 (hP.imp_of_mem fun ha _ hab => by have := hpos' _ ha; omega)
      exact (idx_sublist L _ hP'').cons x

/-! ## Lookups -/

theorem lookup_mem {β} : ∀ {l : List (Nat × β)} {a : Nat} {b : β},
    (l.map (·.1)).Nodup → (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => by cases h
  | (a', b') :: l, a, b, hn, h => by
    rw [List.lookup_cons]
    rcases List.mem_cons.1 h with e | h'
    · cases e; simp
    · have hne : a ≠ a' := by
        intro e; subst e
        exact (List.nodup_cons.1 hn).1 (List.mem_map.2 ⟨_, h', rfl⟩)
      have : (a == a') = false := by simpa using hne
      rw [this]
      exact lookup_mem (List.nodup_cons.1 hn).2 h'

theorem lookup_append_left {β} : ∀ {l₁ : List (Nat × β)} (l₂ : List (Nat × β)) {a : Nat} {b : β},
    l₁.lookup a = some b → (l₁ ++ l₂).lookup a = some b
  | [], _, _, _, h => by cases h
  | (a', b') :: l, l₂, a, b, h => by
    rw [List.cons_append, List.lookup_cons]
    rw [List.lookup_cons] at h
    split
    · rename_i e; simp [e] at h; simp [h]
    · rename_i e; simp [e] at h; exact lookup_append_left l₂ h

theorem lookup_append_right {β} : ∀ {l₁ : List (Nat × β)} (l₂ : List (Nat × β)) {a : Nat},
    a ∉ l₁.map (·.1) → (l₁ ++ l₂).lookup a = l₂.lookup a
  | [], _, _, _ => rfl
  | (a', b') :: l, l₂, a, h => by
    rw [List.cons_append, List.lookup_cons]
    have : (a == a') = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; exact h (by simp)
    rw [this]
    exact lookup_append_right l₂ (fun h' => h (List.mem_cons_of_mem _ h'))

/-! ## The diff -/

/-- `diffLines_correct` for any delete and insert functions given by their
defining equations, and any proposal of kept index pairs that is a common
subsequence. -/
theorem diff_generic {β} {V : List Op} (hV : Hist V) {d : Doc} (hd : SpecDenotes V d)
    {old : List (OpId × β)} (hold : old.map (·.1) = d) (new : List β) {next : Nat}
    (hfresh : ∀ o ∈ V, o.id < next) (base : List Nat) (hbase : ∀ i, i ∈ base ↔ i ∈ V.map (·.id))
    (pairs : List (Nat × Nat))
    (hP : pairs.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2))
    (hM : ∀ p ∈ pairs, ∃ y, (old.map (·.2))[p.1]? = some y ∧ new[p.2]? = some y)
    (km : List (Option OpId))
    (hkm : km = (List.range new.length).map fun j =>
      (pairs.find? (·.2 == j)).bind fun p => (old.map (·.1))[p.1]?)
    (kept : List OpId) (hkept : kept = pairs.filterMap fun p => (old.map (·.1))[p.1]?)
    (fdel : List OpId → List Nat → Nat → List Op × List Nat × Nat)
    (hdnil : ∀ past n, fdel [] past n = ([], past, n))
    (hdcons : ∀ x xs past n, fdel (x :: xs) past n = if kept.contains x then fdel xs past n else
      ((⟨n, .del x, past⟩ : Op) :: (fdel xs (past ++ [n]) (n + 1)).1, (fdel xs (past ++ [n]) (n + 1)).2))
    (fins : Nat → List β → List OpId → List Nat → Nat → List Op × List (Nat × β) × Nat)
    (hinil : ∀ j doc past n, fins j [] doc past n = ([], [], n))
    (hikeep : ∀ j y ys doc past n x, km[j]? = some (some x) →
      fins j (y :: ys) doc past n = fins (j + 1) ys (doc ++ [x]) past n)
    (hiins : ∀ j y ys doc past n, (∀ x, km[j]? ≠ some (some x)) → fins j (y :: ys) doc past n =
      ((⟨n, .ins (upA doc) (downA ((km.drop (j + 1)).filterMap id)), past⟩ : Op) ::
          (fins (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).1,
        (n, y) :: (fins (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).2.1,
        (fins (j + 1) ys (doc ++ [n]) (past ++ [n]) (n + 1)).2.2))
    {dels : List Op} {past : List Nat} {n₁ : Nat}
    (h₁ : fdel (old.map (·.1)) base next = (dels, past, n₁))
    {ins : List Op} {texts : List (Nat × β)} {n₂ : Nat}
    (h₂ : fins 0 new [] past n₁ = (ins, texts, n₂)) :
    Hist (V ++ (dels ++ ins)) ∧ next ≤ n₂ ∧ (∀ o ∈ dels ++ ins, next ≤ o.id ∧ o.id < n₂) ∧
      ((dels ++ ins).map (·.id)).Nodup ∧ (∀ p ∈ texts, next ≤ p.1 ∧ p.1 < n₂) ∧
      ∃ d', SpecDenotes (V ++ (dels ++ ins)) d' ∧
        d'.mapM (fun x => (texts ++ old).lookup x) = some new := by
  obtain ⟨hdn, hdmem, -, -⟩ := Sound.exec_sound_parts hd.2.1
  have hdV : ∀ x ∈ d, x < next := by
    intro x hx
    obtain ⟨p, hp, hid, -⟩ := Proof.mem_inserted.1 ((hdmem x).1 hx).1
    have := hfresh p hp; rw [hid] at this; exact this
  -- the deletes
  obtain ⟨hc₁, hd₂, hd₃, hd₄⟩ := del_chain (fun x => kept.contains x) fdel hdnil hdcons
    (old.map (·.1)) base next V [] hbase hfresh
  rw [h₁] at hc₁ hd₂ hd₃ hd₄
  simp only at hc₁ hd₂ hd₃ hd₄
  -- kept lines
  have hks : List.Sublist kept (old.map (·.1)) := by
    rw [hkept, ← Function.comp_def (g := Prod.fst), ← List.filterMap_map]
    exact idx_sublist _ _ (List.pairwise_map.2 (hP.imp fun h => h.1))
  have hk₁ : (old.map (·.1)).filter (fun x => kept.contains x) = kept :=
    filter_contains_sublist (hold ▸ hdn) hks
  have hk₂ : km.filterMap id = kept := by
    rw [hkm, hkept, List.range_eq_range']
    refine keep_filterMap _ new.length 0 pairs (hP.imp fun h => h.2) fun p hp => ⟨Nat.zero_le _, ?_⟩
    obtain ⟨y, -, hy⟩ := hM p hp
    have := (List.getElem?_eq_some_iff.1 hy).1
    omega
  have hkmlen : km.length = new.length := by rw [hkm]; simp
  rw [List.nil_append, hk₁, hold] at hc₁
  -- the inserts
  have hpast : ∀ i, i ∈ past ↔ i ∈ (V ++ dels).map (·.id) := by
    intro i; rw [hd₄, List.map_append, List.mem_append, List.mem_append, hbase]
  have hW : ∀ o ∈ V ++ dels, o.id < n₁ := by
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact Nat.lt_of_lt_of_le (hfresh o ho) hd₃
    · have : o.id ∈ List.range' next (n₁ - next) := hd₂ ▸ List.mem_map_of_mem ho
      have := List.mem_range'_1.1 this
      simp only [OpId] at this ⊢
      omega
  obtain ⟨⟨E, hE, hlook⟩, hi₂, hi₃, hi₄⟩ :=
    ins_chain km fins hinil hikeep hiins new 0 [] past n₁ (V ++ dels) hpast hW
  rw [h₂] at hE hlook hi₂ hi₃ hi₄
  simp only at hE hlook hi₂ hi₃ hi₄
  rw [List.drop_zero, hk₂, Nat.zero_add, List.drop_eq_nil_of_le (by omega)] at hE
  simp only [List.nil_append, List.filterMap_nil, List.append_nil] at hE
  obtain ⟨hH, hS⟩ := chain_spec (chain_append hc₁ hE) hV hd
  -- ids
  have hids : (dels ++ ins).map (·.id) = List.range' next (n₂ - next) := by
    rw [List.map_append, hd₂, hi₂]
    have e : List.range' n₁ (n₂ - n₁) = List.range' (next + 1 * (n₁ - next)) (n₂ - n₁) := by
      congr 1; omega
    rw [e, List.range'_append]; congr 1; omega
  have hmem : ∀ i, i ∈ (dels ++ ins).map (·.id) → next ≤ i ∧ i < n₂ := by
    intro i hi
    rw [hids] at hi
    have := List.mem_range'_1.1 hi
    omega
  have htexts : ∀ p ∈ texts, n₁ ≤ p.1 ∧ p.1 < n₂ := by
    intro p hp
    have : p.1 ∈ ins.map (·.id) := hi₃ ▸ List.mem_map_of_mem hp
    rw [hi₂] at this
    have := List.mem_range'_1.1 this
    omega
  have htnd : (texts.map (·.1)).Nodup := by rw [hi₃, hi₂]; exact List.nodup_range' 1
  refine ⟨hH, by omega, fun o ho => hmem _ (List.mem_map_of_mem ho), by rw [hids]; exact List.nodup_range' 1,
    fun p hp => ⟨Nat.le_trans hd₃ (htexts p hp).1, (htexts p hp).2⟩, E, hS, ?_⟩
  apply hlook
  · intro q hq
    exact lookup_append_left _ (lookup_mem htnd hq)
  · intro k x hx
    rw [Nat.zero_add, hkm, List.getElem?_map] at hx
    rcases hk : (List.range new.length)[k]? with _ | k'
    · rw [hk] at hx; cases hx
    rw [hk] at hx
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hk
    simp only [List.getElem_range, Option.map_some, Option.some.injEq] at hx
    obtain ⟨p, hfind, hpx⟩ := Option.bind_eq_some_iff.1 hx
    have hpk : p.2 = k := by simpa using List.find?_some hfind
    have hp := List.mem_of_find?_eq_some hfind
    obtain ⟨y, hy₁, hy₂⟩ := hM p hp
    rw [List.getElem?_map] at hpx hy₁
    rcases ho : old[p.1]? with _ | ⟨x', y'⟩
    · rw [ho] at hpx; cases hpx
    rw [ho] at hpx hy₁
    simp only [Option.map_some, Option.some.injEq] at hpx hy₁
    subst hpx; subst hy₁
    have hxo : (x', y') ∈ old := List.mem_of_getElem? ho
    have hxd : x' ∈ d := hold ▸ List.mem_map_of_mem (f := (·.1)) hxo
    have hxt : x' ∉ texts.map (·.1) := by
      intro h
      obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      have := htexts q hq
      have := hdV x' hxd
      have e2 : q.1 = x' := e
      simp only [OpId] at *
      omega
    rw [lookup_append_right _ hxt, lookup_mem (hold ▸ hdn) hxo, ← hpk, hy₂]

end Mochi.Impl.DiffProof
