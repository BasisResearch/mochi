import Mochi.Lines.Graggle
import Mochi.Lines.Proof.Sound

/-!
# Helpers for `exec_swap`

The argument keeps the schedule and changes only the placements.

Let `S` be the ids of a run's final state, tombstones included. The state at
each moment is `S` filtered to the lines inserted so far, each flagged with
whether it has been deleted yet (`view`), and every graggle edge goes forward
in `S` (`Fwd`, from `shadow_of_runs`). Conversely, for a schedule whose
presence conditions hold (`Pres`: each insert's anchors are present and its
own line is not, and each delete's line is present), *any* duplicate-free
order of the same ids with every edge forward is the final order of a run of
that schedule (`runs_of_shadow`).

So to swap adjacent live lines `a` and `b` that are reach-incomparable, take
the shadow `P ++ a :: T ++ b :: Q` of the given run (`T` all tombstones), split
`T` into the part `T₁` reachable from `a` and the rest `T₂`, and use the order
`P ++ T₂ ++ b :: a :: T₁ ++ Q`, which still has every edge forward.

Neither the no-zombie hypothesis nor `Hist` is needed. Checked by brute force
before formalising (same schedule, this exact reordering, zombies included).
-/

namespace Mochi.Lines.SwapProof

open Mochi.Lines
open List (Sublist)
open scoped List

/-! ## Generic list facts: `[x, y] <+ L` as "x before y" -/

theorem before_mem {α} {L : List α} {x y : α} (h : [x, y] <+ L) : x ∈ L ∧ y ∈ L :=
  ⟨h.subset (by simp), h.subset (by simp)⟩

theorem before_asymm {α} : ∀ {L : List α} {x y : α}, L.Nodup → [x, y] <+ L → [y, x] <+ L → False
  | [], _, _, _, h, _ => by simp at h
  | a :: L, x, y, hn, h₁, h₂ => by
    have hn' := List.nodup_cons.1 hn
    rcases List.sublist_cons_iff.1 h₁ with g₁ | ⟨r₁, e₁, s₁⟩ <;>
    rcases List.sublist_cons_iff.1 h₂ with g₂ | ⟨r₂, e₂, s₂⟩
    · exact before_asymm hn'.2 g₁ g₂
    · simp at e₂; obtain ⟨rfl, rfl⟩ := e₂
      exact hn'.1 (before_mem g₁).2
    · simp at e₁; obtain ⟨rfl, rfl⟩ := e₁
      exact hn'.1 (before_mem g₂).2
    · simp at e₁ e₂; obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
      exact hn'.1 (by simpa using s₁)

theorem before_trans {α} : ∀ {L : List α} {x y z : α}, L.Nodup → [x, y] <+ L → [y, z] <+ L → [x, z] <+ L
  | [], _, _, _, _, h, _ => by simp at h
  | a :: L, x, y, z, hn, h₁, h₂ => by
    have hn' := List.nodup_cons.1 hn
    rcases List.sublist_cons_iff.1 h₁ with g₁ | ⟨r₁, e₁, s₁⟩ <;>
    rcases List.sublist_cons_iff.1 h₂ with g₂ | ⟨r₂, e₂, s₂⟩
    · exact (before_trans hn'.2 g₁ g₂).cons a
    · simp at e₂; obtain ⟨rfl, rfl⟩ := e₂
      exact absurd (before_mem g₁).2 hn'.1
    · simp at e₁; obtain ⟨rfl, rfl⟩ := e₁
      exact List.cons_sublist_cons.2 (List.singleton_sublist.2 (before_mem g₂).2)
    · simp at e₁ e₂; obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
      exact absurd (by simpa using s₁) hn'.1

theorem before_total {α} : ∀ {L : List α} {x y : α}, x ∈ L → y ∈ L → x ≠ y → [x, y] <+ L ∨ [y, x] <+ L
  | [], _, _, hx, _, _ => by simp at hx
  | a :: L, x, y, hx, hy, hne => by
    rcases List.mem_cons.1 hx with rfl | gx <;> rcases List.mem_cons.1 hy with rfl | gy
    · exact absurd rfl hne
    · exact Or.inl (List.cons_sublist_cons.2 (List.singleton_sublist.2 gy))
    · exact Or.inr (List.cons_sublist_cons.2 (List.singleton_sublist.2 gx))
    · rcases before_total gx gy hne with h | h
      · exact Or.inl (h.cons a)
      · exact Or.inr (h.cons a)

/-- In `X ++ x :: Y` (no duplicates), whatever comes before `x` is in `X`. -/
theorem before_split_left {α} {x u : α} {Y : List α} : ∀ {X : List α},
    (X ++ x :: Y).Nodup → [u, x] <+ X ++ x :: Y → u ∈ X
  | [], hn, h => by
    have hn' := List.nodup_cons.1 hn
    rcases List.sublist_cons_iff.1 h with h | ⟨r, e, s⟩
    · exact absurd (before_mem h).2 hn'.1
    · simp at e; obtain ⟨rfl, rfl⟩ := e
      exact absurd (by simpa using s) hn'.1
  | a :: X, hn, h => by
    rcases List.sublist_cons_iff.1 h with h | ⟨r, e, _⟩
    · exact List.mem_cons_of_mem _ (before_split_left (List.nodup_cons.1 hn).2 h)
    · simp at e; obtain ⟨rfl, rfl⟩ := e
      exact List.mem_cons_self ..

/-- In `X ++ x :: Y` (no duplicates), whatever comes after `x` is in `Y`. -/
theorem before_split_right {α} {x v : α} {Y : List α} : ∀ {X : List α},
    (X ++ x :: Y).Nodup → [x, v] <+ X ++ x :: Y → v ∈ Y
  | [], hn, h => by
    have hn' := List.nodup_cons.1 hn
    rcases List.sublist_cons_iff.1 h with h | ⟨r, e, s⟩
    · exact absurd (before_mem h).1 hn'.1
    · simp at e; obtain ⟨_, rfl⟩ := e
      simpa using s
  | a :: X, hn, h => by
    have hn' := List.nodup_cons.1 hn
    rcases List.sublist_cons_iff.1 h with h | ⟨r, e, s⟩
    · exact before_split_right hn'.2 h
    · simp at e; obtain ⟨rfl, rfl⟩ := e
      exact (hn'.1 (by simp)).elim

theorem idxOf?_append_of_mem {α} [BEq α] [LawfulBEq α] {x : α} {Y : List α} :
    ∀ {X : List α}, x ∈ X → ∃ i, i < X.length ∧ (X ++ Y).idxOf? x = some i
  | [], h => by simp at h
  | a :: X, h => by
    rw [List.cons_append, List.idxOf?_cons]
    by_cases hax : a = x
    · subst hax; exact ⟨0, by simp, by simp⟩
    · have hx : x ∈ X := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hax
        · exact h
      obtain ⟨i, hi, e⟩ := idxOf?_append_of_mem (Y := Y) hx
      exact ⟨i + 1, by simp; omega, by simp [hax, e]⟩

theorem idxOf?_append_of_not_mem {α} [BEq α] [LawfulBEq α] {x : α} {Y : List α} :
    ∀ {X : List α}, x ∉ X → (X ++ Y).idxOf? x = (Y.idxOf? x).map (· + X.length)
  | [], _ => by simp
  | a :: X, h => by
    have hax : a ≠ x := fun e => h (e ▸ List.mem_cons_self ..)
    rw [List.cons_append, List.idxOf?_cons]
    simp only [beq_iff_eq, hax, ite_false]
    rw [idxOf?_append_of_not_mem (fun hx => h (List.mem_cons_of_mem _ hx))]
    cases Y.idxOf? x <;> simp; omega

theorem pairwise_swap_back {α} {R : α → α → Prop} (ht : ∀ x y z, R x y → R y z → R x z)
    {P T Q : List α} {a b : α} (p : α → Bool) (hp : ∀ t, p t = true ↔ R a t)
    (hS : (P ++ a :: (T ++ b :: Q)).Pairwise (fun x y => ¬ R y x))
    (hab : ¬ R a b) :
    (P ++ (T.filter (fun t => !p t) ++ b :: a :: (T.filter p ++ Q))).Pairwise
      (fun x y => ¬ R y x) := by
  have sub₁ : T.filter p ⊆ T := (List.filter_sublist).subset
  have sub₂ : T.filter (fun t => !p t) ⊆ T := (List.filter_sublist).subset
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at hS ⊢
  obtain ⟨hP, ⟨haT, hT, ⟨hbQ, hQ⟩, hTb⟩, hPr⟩ := hS
  refine ⟨hP, ⟨hT.sublist List.filter_sublist, ⟨?_, ?_, hT.sublist List.filter_sublist, hQ, ?_⟩, ?_⟩, ?_⟩
  · intro y hy
    rcases hy with rfl | hy | hy
    · exact hab
    · intro hyb
      exact hab (ht _ _ _ ((hp y).1 (List.mem_filter.1 hy).2) hyb)
    · exact hbQ y hy
  · intro y hy
    rcases hy with hy | hy
    · exact haT y (Or.inl (sub₁ hy))
    · exact haT y (Or.inr (Or.inr hy))
  · intro x hx y hy; exact hTb x (sub₁ hx) y (Or.inr hy)
  · intro x hx y hy
    have hxT := sub₂ hx
    have hnx : ¬ R a x := fun h => by
      have := (List.mem_filter.1 hx).2; simp [(hp x).2 h] at this
    rcases hy with rfl | rfl | hy | hy
    · exact hTb x hxT _ (Or.inl rfl)
    · exact hnx
    · intro hyx; exact hnx (ht _ _ _ ((hp y).1 (List.mem_filter.1 hy).2) hyx)
    · exact hTb x hxT y (Or.inr hy)
  · intro x hx y hy
    rcases hy with hy | rfl | rfl | hy | hy
    · exact hPr x hx y (Or.inr (Or.inl (sub₂ hy)))
    · exact hPr x hx _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hPr x hx _ (Or.inl rfl)
    · exact hPr x hx y (Or.inr (Or.inl (sub₁ hy)))
    · exact hPr x hx y (Or.inr (Or.inr (Or.inr hy)))

theorem perm_swap_back {α} {P T Q : List α} {a b : α} (p : α → Bool) :
    (P ++ (T.filter (fun t => !p t) ++ b :: a :: (T.filter p ++ Q))).Perm
      (P ++ a :: (T ++ b :: Q)) := by
  apply List.Perm.append_left
  have hT : (T.filter (fun t => !p t) ++ T.filter p).Perm T :=
    List.perm_append_comm.trans (List.filter_append_perm p T)
  calc T.filter (fun t => !p t) ++ b :: a :: (T.filter p ++ Q)
      _ ~ b :: (T.filter (fun t => !p t) ++ a :: (T.filter p ++ Q)) := List.perm_middle
      _ ~ b :: a :: (T.filter (fun t => !p t) ++ (T.filter p ++ Q)) := List.Perm.cons _ List.perm_middle
      _ ~ a :: b :: (T.filter (fun t => !p t) ++ (T.filter p ++ Q)) := List.Perm.swap _ _ _
      _ = a :: b :: ((T.filter (fun t => !p t) ++ T.filter p) ++ Q) := by simp
      _ ~ a :: b :: (T ++ Q) := ((hT.append_right Q).cons b).cons a
      _ ~ a :: (T ++ b :: Q) := List.Perm.cons _ List.perm_middle.symm

/-! ## Anchors in `full` -/

theorem full_nodup' {S : Doc} (h : S.Nodup) : (full S).Nodup := Sound.full_nodup h

theorem full_sublist {D S : Doc} (h : D <+ S) : full D <+ full S := by
  unfold full; exact ((h.map _).append_right _).cons_cons _

theorem atoms_before {S : Doc} {x y : OpId} (h : [x, y] <+ S) :
    [Anchor.atom x, .atom y] <+ full S := by
  unfold full
  exact ((h.map Anchor.atom).trans (List.sublist_append_left _ _)).trans (List.sublist_cons_self _ _)

theorem not_before_start {S : Doc} {z : Anchor} (hn : S.Nodup) (h : [z, .start] <+ full S) : False := by
  have hnf := full_nodup' hn
  unfold full at hnf h
  exact List.not_mem_nil (before_split_left (X := []) hnf h)

theorem not_stop_before {S : Doc} {z : Anchor} (hn : S.Nodup) (h : [.stop, z] <+ full S) : False := by
  have hnf := full_nodup' hn
  unfold full at hnf h
  exact List.not_mem_nil (before_split_right (X := Anchor.start :: S.map .atom) (Y := []) hnf h)

theorem full_before_cases {S : Doc} {y x : Anchor} (h : [y, x] <+ full S) :
    y = .start ∨ x = .stop ∨ ∃ c d, y = .atom c ∧ x = .atom d ∧ [c, d] <+ S := by
  unfold full at h
  rcases List.sublist_cons_iff.1 h with h | ⟨r, e, _⟩
  · obtain ⟨l₁, l₂, e, h₁, h₂⟩ := List.sublist_append_iff.1 h
    rcases l₂ with _ | ⟨z, l₂⟩
    · simp at e; subst e
      obtain ⟨l', hl', e'⟩ := List.sublist_map_iff.1 h₁
      rcases l' with _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩ <;> simp at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact Or.inr (Or.inr ⟨c, d, rfl, rfl, hl'⟩)
    · have hz : z = .stop ∧ l₂ = [] := by
        rcases List.sublist_cons_iff.1 h₂ with h₂ | ⟨r, e, h₃⟩
        · simp at h₂
        · simp at e; obtain ⟨rfl, rfl⟩ := e; simpa using h₃
      obtain ⟨rfl, rfl⟩ := hz
      rcases l₁ with _ | ⟨w, _ | ⟨w₂, l₁⟩⟩ <;> simp at e
      exact Or.inr (Or.inl e.2)
  · simp at e; exact Or.inl e.1

theorem mem_full_mono {S S' : Doc} (hm : ∀ x, x ∈ S → x ∈ S') {z : Anchor} (h : z ∈ full S) :
    z ∈ full S' := by
  cases z <;> simp [full] at h ⊢
  exact hm _ h

/-! ## Facts about `insertAt` -/

theorem insertAt_append {α} (c : α) : ∀ (X Y : List α), insertAt c X.length (X ++ Y) = X ++ c :: Y
  | [], Y => by cases Y <;> rfl
  | x :: X, Y => by
    show x :: insertAt c X.length (X ++ Y) = _
    rw [insertAt_append c X Y]; rfl

theorem mem_insertAt {α} {c x : α} {m : Nat} {D : List α} : x ∈ insertAt c m D ↔ x = c ∨ x ∈ D := by
  rw [Sound.insertAt_eq]
  conv => rhs; rw [← List.take_append_drop m D]
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem nodup_insertAt {α} {c : α} {m : Nat} {D : List α} (hc : c ∉ D) (hn : D.Nodup) :
    (insertAt c m D).Nodup := by
  rw [Sound.insertAt_eq]
  refine (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨?_, ?_⟩)
  · rwa [List.take_append_drop]
  · rwa [List.take_append_drop]

theorem sublist_insertAt {α} {c : α} {m : Nat} {D : List α} : D <+ insertAt c m D := by
  rw [Sound.insertAt_eq]
  conv => lhs; rw [← List.take_append_drop m D]
  exact (List.sublist_cons_self _ _).append_left _

theorem ids_insertAt {c : OpId × Bool} : ∀ {m : Nat} {s : State},
    State.ids (insertAt c m s) = insertAt c.1 m s.ids
  | 0, s => by simp [insertAt, State.ids]
  | _ + 1, [] => by simp [insertAt, State.ids]
  | m + 1, p :: s => by
    show p.1 :: State.ids (insertAt c m s) = p.1 :: insertAt c.1 m (State.ids s)
    rw [ids_insertAt]

/-- Inserting at a position between the indices of `u` and `v` puts the new
line after `u` and before `v`. -/
theorem ins_before {D : Doc} {c : OpId} {u v : Anchor} {i j m : Nat}
    (hi : (full D).idxOf? u = some i) (hj : (full D).idxOf? v = some j) (him : i ≤ m) (hmj : m < j) :
    [u, .atom c] <+ full (insertAt c m D) ∧ [.atom c, v] <+ full (insertAt c m D) := by
  obtain ⟨hilt, hieq, -⟩ := List.idxOf?_eq_some_iff.1 hi
  obtain ⟨hjlt, hjeq, -⟩ := List.idxOf?_eq_some_iff.1 hj
  have hlen : (full D).length = D.length + 2 := by simp [full]
  have hmD : m ≤ D.length := by omega
  have hX : (D.take m).length = m := by simp; omega
  have hF : full D = (Anchor.start :: (D.take m).map .atom) ++ ((D.drop m).map .atom ++ [.stop]) := by
    have e := List.take_append_drop m D
    unfold full
    conv => lhs; rw [← e]
    rw [List.map_append]; simp only [List.cons_append, List.append_assoc]
  have hF₁ : full (insertAt c m D) =
      (Anchor.start :: (D.take m).map .atom) ++ .atom c :: ((D.drop m).map .atom ++ [.stop]) := by
    rw [Sound.insertAt_eq]; simp [full]
  have hu : u ∈ Anchor.start :: (D.take m).map .atom := by
    have e : (full D)[i]? = some u := by rw [List.getElem?_eq_getElem hilt, hieq]
    rw [hF, List.getElem?_append_left (by simp; omega)] at e
    exact List.mem_of_getElem? e
  have hv : v ∈ (D.drop m).map .atom ++ [.stop] := by
    have e : (full D)[j]? = some v := by rw [List.getElem?_eq_getElem hjlt, hjeq]
    rw [hF, List.getElem?_append_right (by simp; omega)] at e
    exact List.mem_of_getElem? e
  rw [hF₁]
  exact ⟨(List.singleton_sublist.2 hu).append (List.singleton_sublist.2 (List.mem_cons_self ..)),
    (List.cons_sublist_cons.2 (List.singleton_sublist.2 hv)).trans (List.sublist_append_right _ _)⟩

/-! ## Runs of a fixed schedule, described by the final order of ids -/

/-- Lines inserted so far, after `o`. -/
def updP (o : Op) (pr : OpId → Bool) : OpId → Bool :=
  match o.raw with
  | .ins _ _ => fun x => x == o.id || pr x
  | .del _ => pr

/-- Lines not yet deleted, after `o`. -/
def updA (o : Op) (al : OpId → Bool) : OpId → Bool :=
  match o.raw with
  | .ins _ _ => fun x => x == o.id || al x
  | .del y => fun x => al x && x != y

def finP : (OpId → Bool) → List Op → OpId → Bool
  | pr, [] => pr
  | pr, o :: l => finP (updP o pr) l

def finA : (OpId → Bool) → List Op → OpId → Bool
  | al, [] => al
  | al, o :: l => finA (updA o al) l

def APres (pr : OpId → Bool) : Anchor → Prop
  | .atom x => pr x = true
  | _ => True

/-- The presence conditions of a schedule, which do not depend on placement. -/
def Pres : (OpId → Bool) → List Op → Prop
  | _, [] => True
  | pr, o :: l => (match o.raw with
      | .ins u v => pr o.id = false ∧ APres pr u ∧ APres pr v
      | .del x => pr x = true) ∧ Pres (updP o pr) l

/-- Every edge created by `l` goes forward in `S`. -/
def Fwd (S : Doc) (l : List Op) : Prop := ∀ e ∈ edges l, [e.src, e.dst] <+ full S

/-- The state with order `S`, present lines `pr` and live lines `al`. -/
def view (S : Doc) (pr al : OpId → Bool) : State := (S.filter pr).map fun x => (x, al x)

theorem fwd_tail {S : Doc} {o : Op} {l : List Op} (h : Fwd S (o :: l)) : Fwd S l :=
  fun e he => h e (by simp only [edges, List.flatMap_cons, List.mem_append] at he ⊢; exact Or.inr he)

theorem fwd_head {S : Doc} {o : Op} {l : List Op} {u v : Anchor} (hr : o.raw = .ins u v)
    (h : Fwd S (o :: l)) : [u, .atom o.id] <+ full S ∧ [.atom o.id, v] <+ full S := by
  have h₁ := h ⟨u, .atom o.id, o⟩ (by simp [edges, List.flatMap_cons, hr])
  have h₂ := h ⟨.atom o.id, v, o⟩ (by simp [edges, List.flatMap_cons, hr])
  exact ⟨h₁, h₂⟩

theorem fwd_cons {S : Doc} {o : Op} {l : List Op}
    (hh : ∀ u v, o.raw = .ins u v → [u, .atom o.id] <+ full S ∧ [.atom o.id, v] <+ full S)
    (ht : Fwd S l) : Fwd S (o :: l) := by
  intro e he
  simp only [edges, List.flatMap_cons, List.mem_append] at he
  rcases he with he | he
  · revert he
    cases hr : o.raw with
    | ins u v =>
      intro he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hh u v hr).1
      · exact (hh u v hr).2
    | del x => intro he; simp at he
  · exact ht e he

theorem flags_view {s : State} {f : OpId → Bool} (h : ∀ p ∈ s, p.2 = f p.1) :
    s = s.ids.map fun x => (x, f x) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    show p :: s = (p.1, f p.1) :: (State.ids s).map _
    rw [← ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), ← h p (List.mem_cons_self ..)]

theorem apres_of_mem {D : Doc} {u : Anchor} (h : u ∈ full D) :
    APres (fun x => decide (x ∈ D)) u := by
  cases u <;> simp_all [APres, full]

/-- Phase 1: a run's final ids, in order, with every edge forward. -/
theorem shadow_of_runs : ∀ (l : List Op) (s sf : State) (al : OpId → Bool), sf ∈ runs l s →
    s.ids.Nodup → (∀ p ∈ s, p.2 = al p.1) →
    Pres (fun x => decide (x ∈ s.ids)) l ∧ Fwd sf.ids l ∧ s.ids <+ sf.ids ∧ sf.ids.Nodup ∧
      (∀ p ∈ sf, p.2 = finA al l p.1) ∧
      (∀ x, x ∈ sf.ids ↔ finP (fun x => decide (x ∈ s.ids)) l x = true)
  | [], s, sf, al, h, hn, hf => by
    simp only [runs, List.mem_singleton] at h; subst h
    exact ⟨trivial, fun e he => by simp [edges] at he, List.Sublist.refl _, hn, hf,
      fun x => by simp [finP]⟩
  | o :: l, s, sf, al, h, hn, hf => by
    simp only [runs, List.mem_flatMap] at h
    obtain ⟨s₁, h₁, h⟩ := h
    rcases Sound.mem_step h₁ with ⟨x, hr, hx, rfl⟩ | ⟨u, v, i, j, k, hr, hc, hi, hj, hk, rfl⟩
    · have hids : State.ids (s.map fun p => (p.1, p.2 && p.1 != x)) = s.ids := by
        simp [State.ids]
      have ih := shadow_of_runs l _ sf (updA o al) h (hids ▸ hn) (by
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        simp [updA, hr, hf q hq])
      rw [hids] at ih
      obtain ⟨hP, hF, hsub, hn', hfl, hmem⟩ := ih
      have hup : updP o (fun x => decide (x ∈ s.ids)) = fun x => decide (x ∈ s.ids) := by
        unfold updP; rw [hr]
      refine ⟨⟨?_, by rw [hup]; exact hP⟩, fwd_cons (fun u v h => by rw [hr] at h; cases h) hF,
        hsub, hn', hfl, ?_⟩
      · show (match o.raw with
          | .ins u v => _ ∧ _ ∧ _
          | .del x => _)
        rw [hr]; simpa using hx
      · intro y; rw [hmem y]; show _ ↔ finP (updP o _) l y = true; rw [hup]
    · have hc' : o.id ∉ s.ids := hc
      have hids : State.ids (insertAt (o.id, true) (i + k) s) = insertAt o.id (i + k) s.ids :=
        ids_insertAt
      have ih := shadow_of_runs l _ sf (updA o al) h (hids ▸ nodup_insertAt hc' hn) (by
        intro p hp
        rcases mem_insertAt.1 hp with rfl | hp
        · simp [updA, hr]
        · have hp1 : p.1 ≠ o.id := fun e => hc' (e ▸ List.mem_map_of_mem hp)
          simp [updA, hr, hp1, hf p hp])
      rw [hids] at ih
      obtain ⟨hP, hF, hsub, hn', hfl, hmem⟩ := ih
      have hup : updP o (fun x => decide (x ∈ s.ids)) =
          fun x => decide (x ∈ insertAt o.id (i + k) s.ids) := by
        unfold updP; rw [hr]; funext y; by_cases hy : y = o.id <;> simp [mem_insertAt, hy]
      have hfi : State.full s = full s.ids := rfl
      rw [hfi] at hi hj
      have hb := ins_before (c := o.id) (m := i + k) hi hj (by omega) (by omega)
      refine ⟨⟨?_, by rw [hup]; exact hP⟩, fwd_cons (fun u' v' h => ?_) hF,
        sublist_insertAt.trans hsub, hn', hfl, ?_⟩
      · show (match o.raw with
          | .ins u v => _ ∧ _ ∧ _
          | .del x => _)
        rw [hr]
        refine ⟨by simpa using hc', apres_of_mem ?_, apres_of_mem ?_⟩
        · exact List.isSome_idxOf?.1 (by rw [hi]; rfl)
        · exact List.isSome_idxOf?.1 (by rw [hj]; rfl)
      · rw [hr] at h; cases h
        exact ⟨(hb.1).trans (full_sublist hsub), (hb.2).trans (full_sublist hsub)⟩
      · intro y; rw [hmem y]; show _ ↔ finP (updP o _) l y = true; rw [hup]

theorem ids_view {S : Doc} {pr al : OpId → Bool} : (view S pr al).ids = S.filter pr := by
  simp [view, State.ids, Function.comp_def]

theorem step_ins_view {S : Doc} {pr al : OpId → Bool} {o : Op} {u v : Anchor}
    (hr : o.raw = .ins u v) (hS : S.Nodup) (hc : pr o.id = false) (hu : APres pr u)
    (hv : APres pr v) (h₁ : [u, .atom o.id] <+ full S) (h₂ : [.atom o.id, v] <+ full S) :
    view S (updP o pr) (updA o al) ∈ step o (view S pr al) := by
  have hcS : o.id ∈ S := by
    have := (before_mem h₁).2; simpa [full] using this
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hcS
  have hnf := full_nodup' hS
  have hfull : full (A ++ o.id :: B) =
      (Anchor.start :: A.map .atom) ++ Anchor.atom o.id :: (B.map .atom ++ [.stop]) := by
    simp [full]
  rw [hfull] at hnf h₁ h₂
  have hu' := before_split_left hnf h₁
  have hv' := before_split_right hnf h₂
  have hn' := (List.perm_middle.nodup_iff).1 hS
  have hcAB : o.id ∉ A ++ B := (List.nodup_cons.1 hn').1
  have hAB := (List.nodup_append.1 (List.nodup_cons.1 hn').2)
  have hA : (A.filter pr).Nodup := hAB.1.sublist List.filter_sublist
  let g : OpId → OpId × Bool := fun x => (x, al x)
  have hpA : ∀ x ∈ A, updP o pr x = pr x := by
    intro x hx; have : x ≠ o.id := fun e => hcAB (by simp [← e, hx]); simp [updP, hr, this]
  have hpB : ∀ x ∈ B, updP o pr x = pr x := by
    intro x hx; have : x ≠ o.id := fun e => hcAB (by simp [← e, hx]); simp [updP, hr, this]
  have haA : ∀ x ∈ A, updA o al x = al x := by
    intro x hx; have : x ≠ o.id := fun e => hcAB (by simp [← e, hx]); simp [updA, hr, this]
  have haB : ∀ x ∈ B, updA o al x = al x := by
    intro x hx; have : x ≠ o.id := fun e => hcAB (by simp [← e, hx]); simp [updA, hr, this]
  have hD : view (A ++ o.id :: B) pr al = (A.filter pr).map g ++ (B.filter pr).map g := by
    simp [view, List.filter_append, hc, g]
  have hD' : view (A ++ o.id :: B) (updP o pr) (updA o al) =
      (A.filter pr).map g ++ (o.id, true) :: (B.filter pr).map g := by
    have e1 : A.filter (updP o pr) = A.filter pr := List.filter_congr hpA
    have e2 : B.filter (updP o pr) = B.filter pr := List.filter_congr hpB
    have hup : updP o pr o.id = true := by simp [updP, hr]
    have hua : updA o al o.id = true := by simp [updA, hr]
    simp only [view, List.filter_append, List.filter_cons, hup, ↓reduceIte, e1, e2, List.map_append,
      List.map_cons, hua]
    congr 1
    · exact List.map_congr_left (fun x hx => by simp [g, haA x (List.mem_filter.1 hx).1])
    · congr 1
      exact List.map_congr_left (fun x hx => by simp [g, haB x (List.mem_filter.1 hx).1])
  have hids : (view (A ++ o.id :: B) pr al).ids = A.filter pr ++ B.filter pr := by
    rw [ids_view]; simp [List.filter_append, hc]
  have hfD : (view (A ++ o.id :: B) pr al).full =
      Anchor.start :: ((A.filter pr).map .atom ++ ((B.filter pr).map .atom ++ [.stop])) := by
    show Anchor.start :: _ = _; rw [hids]; simp
  -- index of `u`
  obtain ⟨i, hi, him⟩ : ∃ i, (view (A ++ o.id :: B) pr al).full.idxOf? u = some i ∧
      i ≤ (A.filter pr).length := by
    rw [hfD]
    cases u with
    | start => exact ⟨0, by simp [List.idxOf?_cons], by omega⟩
    | stop => simp at hu'
    | atom a =>
      have ha : a ∈ A.filter pr := List.mem_filter.2 ⟨by simpa using hu', hu⟩
      obtain ⟨i, hi, e⟩ := idxOf?_append_of_mem (Y := (B.filter pr).map Anchor.atom ++ [.stop])
        (List.mem_map_of_mem (f := Anchor.atom) ha)
      refine ⟨i + 1, ?_, by simp at hi; omega⟩
      rw [List.idxOf?_cons]; simp [e]
  -- index of `v`
  obtain ⟨j, hj, hmj⟩ : ∃ j, (view (A ++ o.id :: B) pr al).full.idxOf? v = some j ∧
      (A.filter pr).length < j := by
    rw [hfD]
    cases v with
    | start => simp at hv'
    | stop =>
      refine ⟨(B.filter pr).length + (A.filter pr).length + 1, ?_, by omega⟩
      rw [List.idxOf?_cons, idxOf?_append_of_not_mem (by simp), idxOf?_append_of_not_mem (by simp)]
      simp
    | atom b =>
      have hb : b ∈ B.filter pr := List.mem_filter.2 ⟨by simpa using hv', hv⟩
      have hbA : Anchor.atom b ∉ (A.filter pr).map Anchor.atom := by
        simp only [List.mem_map, Anchor.atom.injEq, not_exists, not_and]
        intro x hx e; subst e
        exact hAB.2.2 _ (List.mem_filter.1 hx).1 _ (List.mem_filter.1 hb).1 rfl
      obtain ⟨j, -, e⟩ := idxOf?_append_of_mem (Y := [Anchor.stop])
        (List.mem_map_of_mem (f := Anchor.atom) hb)
      refine ⟨j + (A.filter pr).length + 1, ?_, by omega⟩
      rw [List.idxOf?_cons, idxOf?_append_of_not_mem hbA, e]
      simp
  have hcv : (view (A ++ o.id :: B) pr al).ids.contains o.id = false := by
    rw [hids]; simp [hc]
  unfold step
  rw [hr]
  have hij : i < j := by omega
  simp only [hcv, Bool.false_eq_true, ↓reduceIte, hi, hj, hij]
  simp only [List.mem_map, List.mem_range]
  refine ⟨(A.filter pr).length - i, by omega, ?_⟩
  rw [hD, hD', show i + ((A.filter pr).length - i) = ((A.filter pr).map g).length by simp; omega,
    insertAt_append]

/-- Phase 2: any order of ids with every edge forward is the final order of a
run of a schedule whose presence conditions hold. -/
theorem runs_of_shadow : ∀ (l : List Op) (pr al : OpId → Bool) (S : Doc), S.Nodup →
    (∀ x, pr x = true → x ∈ S) → Pres pr l → Fwd S l →
    view S (finP pr l) (finA al l) ∈ runs l (view S pr al)
  | [], _, _, _, _, _, _, _ => by simp [runs, finP, finA]
  | o :: l, pr, al, S, hn, hpS, hP, hF => by
    simp only [runs, List.mem_flatMap]
    have hP1 := hP.1
    refine ⟨view S (updP o pr) (updA o al), ?_,
      runs_of_shadow l _ _ S hn ?_ hP.2 (fwd_tail hF)⟩
    · revert hP1
      cases hr : o.raw with
      | ins u v =>
        intro hP1
        obtain ⟨hc, hu, hv⟩ := hP1
        obtain ⟨h₁, h₂⟩ := fwd_head hr hF
        exact step_ins_view hr hn hc hu hv h₁ h₂
      | del x =>
        intro hx
        have hxS : (view S pr al).ids.contains x = true := by
          rw [ids_view]; simpa using ⟨hpS x hx, hx⟩
        unfold step; rw [hr]
        simp only [hxS, ↓reduceIte, List.mem_singleton]
        simp [view, updP, updA, hr]
    · intro x hx
      cases hr : o.raw with
      | ins u v =>
        simp only [updP, hr] at hx
        by_cases hxo : x = o.id
        · subst hxo
          have := (before_mem (fwd_head hr hF).1).2; simpa [full] using this
        · simp [hxo] at hx; exact hpS x hx
      | del y => simp only [updP, hr] at hx; exact hpS x hx

/-! ## Reachability and the reordering -/

theorem reach_before {ops l : List Op} {S : Doc} (hn : S.Nodup)
    (hsub : ∀ e ∈ edges ops, e ∈ edges l) (hF : Fwd S l) {u v : Anchor} (h : Reach ops u v) :
    [u, v] <+ full S := by
  induction h with
  | edge he => exact hF _ (hsub _ he)
  | trans _ _ ih₁ ih₂ => exact before_trans (full_nodup' hn) ih₁ ih₂

theorem pairwise_of_fwd {ops l : List Op} {S : Doc} (hn : S.Nodup)
    (hsub : ∀ e ∈ edges ops, e ∈ edges l) (hF : Fwd S l) :
    S.Pairwise (fun x y => ¬ Reach ops (.atom y) (.atom x)) :=
  List.pairwise_iff_forall_sublist.2 fun h hr =>
    before_asymm (full_nodup' hn) (atoms_before h) (reach_before hn hsub hF hr)

theorem fwd_transfer {ops l : List Op} {S S' : Doc} (hn : S.Nodup)
    (hm : ∀ x, x ∈ S → x ∈ S') (hsub : ∀ e ∈ edges l, e ∈ edges ops)
    (hpw : S'.Pairwise (fun x y => ¬ Reach ops (.atom y) (.atom x))) (hF : Fwd S l) : Fwd S' l := by
  intro e he
  have h := hF e he
  have hr : Reach ops e.src e.dst := Reach.edge (hsub e he)
  have hnf := full_nodup' hn
  have hne : e.src ≠ e.dst := fun heq => by rw [heq] at h; exact before_asymm hnf h h
  rcases before_total (mem_full_mono hm (before_mem h).1) (mem_full_mono hm (before_mem h).2) hne
    with h' | h'
  · exact h'
  · rcases full_before_cases h' with hys | hxs | ⟨c, d, hyc, hxd, hcd⟩
    · rw [hys] at h; exact (not_before_start hn h).elim
    · rw [hxs] at h; exact (not_stop_before hn h).elim
    · exact (List.pairwise_iff_forall_sublist.1 hpw hcd (by rw [← hyc, ← hxd]; exact hr)).elim

theorem live_view {S : Doc} {f g : OpId → Bool} :
    (view S f g).live = S.filter (fun x => f x && g x) := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    unfold view at ih ⊢
    cases hf : f x <;> cases hg : g x <;> simp_all [State.live]

theorem edges_perm {l ops : List Op} (hp : l.Perm ops) {e : Edge} :
    e ∈ edges l ↔ e ∈ edges ops := by
  simp only [edges, List.mem_flatMap, hp.mem_iff]

/-- `exec_swap` without the history and no-zombie hypotheses: keep the
schedule, reorder the final state. -/
theorem exec_swap_core {ops : List Op} {p s : Doc} {a b : OpId}
    (he : Exec ops (p ++ a :: b :: s))
    (hab : ¬ Reach ops (.atom a) (.atom b)) :
    Exec ops (p ++ b :: a :: s) := by
  obtain ⟨l, hperm, hresp, sf, hsf, hlive⟩ := he
  obtain ⟨hP, hF, -, hn, hfl, hmem⟩ :=
    shadow_of_runs l [] sf (fun _ => true) hsf (by simp [State.ids]) (by simp)
  have hsub : ∀ e ∈ edges ops, e ∈ edges l := fun e he => (edges_perm hperm).2 he
  have hsub' : ∀ e ∈ edges l, e ∈ edges ops := fun e he => (edges_perm hperm).1 he
  generalize hpr0 : (fun x => decide (x ∈ State.ids ([] : State))) = pr0 at hP hmem
  generalize hf : finP pr0 l = f at hmem
  generalize hg : finA (fun _ => true) l = g at hfl
  have hview : sf = view sf.ids f g := by
    unfold view
    rw [List.filter_eq_self.2 (fun x hx => (hmem x).1 hx)]
    exact flags_view hfl
  generalize hS : sf.ids = S at hview hn hF
  subst hview
  rw [live_view] at hlive
  have hpw := pairwise_of_fwd hn hsub hF
  -- decompose `S` around `a` and `b`
  obtain ⟨P₀, S₂, rfl, hP₀, hS₂⟩ := List.filter_eq_append_iff.1 hlive
  obtain ⟨T₀, S₃, rfl, hT₀, ha, hS₃⟩ := List.filter_eq_cons_iff.1 hS₂
  obtain ⟨T, Q, rfl, hT, hb, hQ⟩ := List.filter_eq_cons_iff.1 hS₃
  have hshape : P₀ ++ (T₀ ++ a :: (T ++ b :: Q)) = (P₀ ++ T₀) ++ a :: (T ++ b :: Q) := by simp
  rw [hshape] at hpw hn
  -- reorder
  have := Classical.propDecidable
  let q : OpId → Bool := fun t => decide (Reach ops (.atom a) (.atom t))
  have hq : ∀ t, q t = true ↔ Reach ops (.atom a) (.atom t) := fun t => by simp [q]
  have hpw' := pairwise_swap_back (R := fun x y => Reach ops (.atom x) (.atom y))
    (fun _ _ _ h₁ h₂ => Reach.trans h₁ h₂) q hq hpw hab
  have hperm' := perm_swap_back (P := P₀ ++ T₀) (T := T) (Q := Q) (a := a) (b := b) q
  have hn' := hperm'.nodup_iff.2 hn
  have hF' := fwd_transfer hn (fun x hx => hperm'.mem_iff.2 hx) hsub' hpw'
    (by rw [← hshape]; exact hF)
  have hrun := runs_of_shadow l pr0 (fun _ => true) _ hn'
    (fun x hx => by subst hpr0; simp [State.ids] at hx) hP hF'
  rw [hf, hg] at hrun
  have h0 : view (P₀ ++ T₀ ++ (T.filter (fun t => !q t) ++ b :: a :: (T.filter q ++ Q))) pr0
      (fun _ => true) = [] := by
    subst hpr0; simp [view, State.ids]
  rw [h0] at hrun
  refine ⟨l, hperm, hresp, _, hrun, ?_⟩
  rw [live_view]
  have hT' : T.filter (fun x => f x && g x) = [] := List.filter_eq_nil_iff.2 hT
  have hT₀' : T₀.filter (fun x => f x && g x) = [] := List.filter_eq_nil_iff.2 hT₀
  have hsub₁ : (T.filter (fun t => !q t)).filter (fun x => f x && g x) = [] :=
    List.eq_nil_of_sublist_nil (hT' ▸ List.filter_sublist.filter _)
  have hsub₂ : (T.filter q).filter (fun x => f x && g x) = [] :=
    List.eq_nil_of_sublist_nil (hT' ▸ List.filter_sublist.filter _)
  simp only [List.filter_append, List.filter_cons, ha, hb, ↓reduceIte, hP₀, hT₀', hsub₁, hsub₂,
    hQ, List.append_nil, List.nil_append]

end Mochi.Lines.SwapProof
