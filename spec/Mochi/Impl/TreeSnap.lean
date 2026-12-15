import Mochi.Impl.TreeKind

/-!
# Tree snapshots, and flattening them, verified

A tree snapshot is its list of ops (the candidates). `apply` and `join` add
the ops not already present, and abstract to the Level A tree view and its
merge (`abs_apply`, `abs_join`).

`flatten` reads a live tree off the candidates, or `none` on a conflict:

1. per inode, the alive candidates (ops on that inode no op on it saw); a
   tombstone together with a place is a zombie file, two different places
   are parallel renames;
2. every placed inode must hang off the root (`rootedAll`, a closure from the
   root down); this rules out zombie directories and cycles (`rooted_of`,
   `rooted_acyclic` in `Tree/Proof.lean`);
3. no two inodes have the same place.

`flatten_sound` and `flatten_complete`: `flatten` returns `t` iff the
candidate graph denotes `t` (`TreeDenotes`), so with `tree_iff_spec`, iff the
tree specification does.
-/

namespace Mochi.Impl.TreeK

open Mochi.Tree

structure TSnap where
  ops : List Op

namespace TSnap

def empty : TSnap := ⟨[]⟩

def apply (l : List Op) (s : TSnap) : TSnap :=
  l.foldl (fun s o => if s.ops.contains o then s else ⟨s.ops ++ [o]⟩) s

def join (a b : TSnap) : TSnap := apply b.ops a

def abs (s : TSnap) : TGraph := render s.ops

theorem mem_apply_ops {s : TSnap} {l : List Op} {o : Op} :
    o ∈ (apply l s).ops ↔ o ∈ s.ops ∨ o ∈ l := by
  induction l generalizing s with
  | nil => simp [apply]
  | cons a l ih =>
    show o ∈ (apply l (if s.ops.contains a then s else ⟨s.ops ++ [a]⟩)).ops ↔ _
    rw [ih]
    by_cases h : s.ops.contains a = true
    · simp only [h, ite_true]
      have ha := List.contains_iff_mem.1 h
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl ha
          · exact Or.inr h
    · simp only [h, Bool.false_eq_true, ite_false]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem abs_empty : abs empty = treeMerge.empty := rfl

theorem abs_apply (l : List Op) (s : TSnap) :
    abs (apply l s) = treeMerge.join (abs s) (treeKind.render l) := by
  show render (apply l s).ops = union (render s.ops) (render l)
  rw [← render_append]
  exact render_perm fun o => by rw [mem_apply_ops, List.mem_append]

theorem abs_join (a b : TSnap) : abs (join a b) = treeMerge.join (abs a) (abs b) :=
  abs_apply b.ops a

end TSnap

/-! ## Flattening -/

/-- The alive targets of inode `f`: its ops that no op on `f` saw. -/
def aliveTargets' (ops : List Op) (f : Inode) : List (Option Loc) :=
  let gr := ops.filter (·.inode == f)
  gr.filterMap fun o => if gr.any (hb o ·) then none else some o.effect

/-- `f`'s place: `some none` if it has none, `none` on a zombie file or
parallel renames. -/
def placeOf (ops : List Op) (f : Inode) : Option (Option Loc) :=
  let xs := aliveTargets' ops f
  let ls := (xs.filterMap id).eraseDups
  if xs.contains none && !ls.isEmpty then none
  else match ls with
    | [] => some none
    | [l] => some (some l)
    | _ => none

/-! ## Modes (C27-R-modes) -/

/-- The kinds `f`'s own ops assert that no later kind-asserting op on `f` saw: its creation's
and every mode change's. The same tip rule `aliveTargets'` uses for places, on the same ops. -/
def modeTargets (ops : List Op) (f : Inode) : List Tree.Kind :=
  let gr := ops.filter fun o => o.inode == f && o.modeKind.isSome
  (gr.filterMap fun o => if gr.any (hb o ·) then none else o.modeKind).eraseDups

/-- `f`'s mode: the kind its unseen ops agree on. `none` when there is no creation op in view
or when two of them DISAGREE, which `modeConflict` is the question for. -/
def modeOf (ops : List Op) (f : Inode) : Option Tree.Kind :=
  match modeTargets ops f with
  | [k] => some k
  | _ => none

/-- **Two changes disagree about `f`'s mode.** Reported beside a tree conflict rather than
instead of the file: the content is still whatever the line CRDT says, and only the bit is
undecided, so the file checks out (as a plain file) and the disagreement is named. -/
def modeConflict (ops : List Op) (f : Inode) : Bool :=
  match modeTargets ops f with
  | [] => false
  | [_] => false
  | _ => true

/-- Every inode whose mode two changes disagree about. -/
def modeConflicts (ops : List Op) : List Inode :=
  (support ops).filter fun f => modeConflict ops f

/-- A mode is decided exactly when it is not disputed and the inode was made in view. -/
theorem modeOf_isSome_iff (ops : List Op) (f : Inode) :
    (modeOf ops f).isSome = true ↔ modeTargets ops f ≠ [] ∧ modeConflict ops f = false := by
  unfold modeOf modeConflict
  cases h : modeTargets ops f with
  | nil => simp
  | cons k ks => cases ks <;> simp

/-- **With no mode op, the only kinds in play are `f`'s own creation kinds**: every tip comes
from a `mk` whose id is `f`. With the id uniqueness a history gives (`Tree.Hist`), that is one
op, so `modeOf` is `Tree.kindOf` -- the reading everything had before C27-R-modes. -/
theorem modeTargets_mk (ops : List Op) (f : Inode) (h : ops.all (fun o => !o.isMode) = true)
    (k : Tree.Kind) (hk : k ∈ modeTargets ops f) :
    ∃ o ∈ ops, Tree.Op.inode o = f ∧ ∃ p n, o.raw = .mk p n k := by
  unfold modeTargets at hk
  rw [List.mem_eraseDups] at hk
  obtain ⟨o, ho, hs⟩ := List.mem_filterMap.1 hk
  have hmem : o ∈ ops := (List.mem_filter.1 ho).1
  have hinode : Tree.Op.inode o = f := by
    have hb := (List.mem_filter.1 ho).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact hb.1
  have hmo : Tree.Op.isMode o = false := by simpa using List.all_eq_true.1 h o hmem
  have hmk : Tree.Op.modeKind o = some k := by
    split at hs
    · cases hs
    · exact hs
  unfold Tree.Op.modeKind at hmk
  unfold Tree.Op.isMode at hmo
  cases hr : o.raw with
  | mk p n k' =>
    rw [hr] at hmk
    simp only [Option.some.injEq] at hmk
    exact ⟨o, hmem, hinode, p, n, by rw [hr, hmk]⟩
  | mv g p n => rw [hr] at hmk; cases hmk
  | rm g => rw [hr] at hmk; cases hmk
  | chmod g p n k' => rw [hr] at hmo; cases hmo

def placesOf (ops : List Op) : Option (List (Inode × Loc)) :=
  (support ops).foldr (fun f acc => acc.bind fun t =>
    (placeOf ops f).map fun x => match x with
      | none => t
      | some l => (f, l) :: t) (some [])

/-- Grow the set of inodes known to hang off the root. -/
def grow (t : List (Inode × Loc)) : Nat → List Inode → List Inode
  | 0, R => R
  | n + 1, R =>
    let new := (t.filter fun e => !R.contains e.1 && match e.2.1 with
      | .root => true
      | .inode d => R.contains d).map (·.1)
    if new.isEmpty then R else grow t n (R ++ new)

def rootedAll (t : List (Inode × Loc)) : Bool :=
  let R := grow t (t.length + 1) []
  t.all fun e => R.contains e.1

def distinctPlaces (t : List (Inode × Loc)) : Bool :=
  t.all fun e => t.all fun e' => e.2 != e'.2 || e.1 == e'.1

def flatten (s : TSnap) : Option (List (Inode × Loc)) :=
  (placesOf s.ops).bind fun t => if rootedAll t && distinctPlaces t then some t else none

/-- A finite tree as a function. -/
def ofList (t : List (Inode × Loc)) : Tree := fun f => t.lookup f

/-! ## Proofs about flattening -/

namespace FlattenProof

open Mochi.Tree.Proof

theorem nodup_eraseDups' {α} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDups' _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length

theorem mem_support {ops : List Op} {f : Inode} : f ∈ support ops ↔ ∃ o ∈ ops, o.inode = f := by
  unfold support
  rw [List.mem_eraseDups, List.mem_map]

theorem nodup_support (ops : List Op) : (support ops).Nodup := nodup_eraseDups' _

theorem alive_support {ops : List Op} {f : Inode} {x : Option Loc} (h : Alive ops f x) :
    f ∈ support ops := by
  obtain ⟨m, hm, hi, -⟩ := alive_iff.1 h
  exact mem_support.2 ⟨m, hm, hi⟩

theorem mem_aliveTargets {ops : List Op} {f : Inode} {x : Option Loc} :
    x ∈ aliveTargets' ops f ↔ Alive ops f x := by
  rw [alive_iff]
  unfold aliveTargets' Proof.Max
  simp only [List.mem_filterMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨o, ⟨ho, hi⟩, h⟩
    split at h
    · cases h
    · next hn =>
      cases h
      refine ⟨o, ho, hi, fun q hq hqi hp => hn ?_, rfl⟩
      exact List.any_eq_true.2 ⟨q, List.mem_filter.2 ⟨hq, by simp [hqi, hi]⟩, by simp [hb, hp]⟩
  · rintro ⟨o, ho, hi, hmax, rfl⟩
    refine ⟨o, ⟨ho, hi⟩, ?_⟩
    rw [ite_eq_right]
    intro h
    obtain ⟨q, hq, hh⟩ := List.any_eq_true.1 h
    rw [List.mem_filter, beq_iff_eq] at hq
    exact hmax q hq.1 (hq.2.trans hi.symm) (by simpa [hb] using hh)

def pick (b : Bool) (ls : List Loc) : Option (Option Loc) :=
  if b && !ls.isEmpty then none else match ls with
    | [] => some none
    | [l] => some (some l)
    | _ => none

theorem placeOf_pick (ops : List Op) (f : Inode) :
    placeOf ops f = pick ((aliveTargets' ops f).contains none)
      (((aliveTargets' ops f).filterMap id).eraseDups) := rfl

theorem pick_eq {b : Bool} {ls : List Loc} {y : Option Loc} (h : pick b ls = some y) :
    (∀ l, y = some l ↔ l ∈ ls) ∧ (b = true → ls = []) ∧
      (∀ l₁ l₂, l₁ ∈ ls → l₂ ∈ ls → l₁ = l₂) := by
  match ls, h with
  | [], h =>
    cases b <;> simp [pick] at h <;> subst h <;> simp
  | [l], h =>
    cases b <;> simp [pick] at h
    subst h
    refine ⟨fun l' => ?_, (fun h => by cases h), fun l₁ l₂ h₁ h₂ => ?_⟩
    · simp [eq_comm]
    · simp at h₁ h₂; rw [h₁, h₂]
  | _ :: _ :: _, h =>
    cases b <;> simp [pick] at h

theorem pick_of {b : Bool} {ls : List Loc} {y : Option Loc} (hnd : ls.Nodup)
    (hb : b = true → ls = []) (hall : ∀ l₁ l₂, l₁ ∈ ls → l₂ ∈ ls → l₁ = l₂)
    (hy : ∀ l, y = some l ↔ l ∈ ls) : pick b ls = some y := by
  match ls, hnd, hb, hall, hy with
  | [], _, _, _, hy =>
    cases y with
    | none => cases b <;> rfl
    | some l => exact absurd ((hy l).1 rfl) List.not_mem_nil
  | [l], _, hb, _, hy =>
    cases b with
    | true => cases hb rfl
    | false =>
      have : y = some l := (hy l).2 (List.mem_singleton_self _)
      subst this; rfl
  | a :: c :: r, hnd, _, hall, _ =>
    have := hall a c (by simp) (by simp)
    subst this
    exact absurd (List.mem_cons_self ..) (List.nodup_cons.1 hnd).1

/-- `f` has at most one alive target. -/
def CleanAt (ops : List Op) (f : Inode) : Prop :=
  (∀ l, Alive ops f none → ¬ Alive ops f (some l)) ∧
  (∀ l₁ l₂, Alive ops f (some l₁) → Alive ops f (some l₂) → l₁ = l₂)

theorem mem_ls {ops : List Op} {f : Inode} {l : Loc} :
    l ∈ ((aliveTargets' ops f).filterMap id).eraseDups ↔ Alive ops f (some l) := by
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact mem_aliveTargets.1 hx
  · intro h; exact ⟨_, mem_aliveTargets.2 h, rfl⟩

theorem contains_none {ops : List Op} {f : Inode} :
    (aliveTargets' ops f).contains none = true ↔ Alive ops f none := by
  rw [List.contains_iff_mem, mem_aliveTargets]

theorem placeOf_eq {ops : List Op} {f : Inode} {y : Option Loc} (h : placeOf ops f = some y) :
    CleanAt ops f ∧ ∀ l, y = some l ↔ Alive ops f (some l) := by
  rw [placeOf_pick] at h
  obtain ⟨hy, hb, hall⟩ := pick_eq h
  refine ⟨⟨fun l h₁ h₂ => ?_, fun l₁ l₂ h₁ h₂ => hall _ _ (mem_ls.2 h₁) (mem_ls.2 h₂)⟩,
    fun l => (hy l).trans mem_ls⟩
  have := hb (contains_none.2 h₁)
  have h₃ := mem_ls.2 h₂
  rw [this] at h₃
  exact List.not_mem_nil h₃

theorem placeOf_of {ops : List Op} {f : Inode} {y : Option Loc} (hc : CleanAt ops f)
    (hy : ∀ l, y = some l ↔ Alive ops f (some l)) : placeOf ops f = some y := by
  rw [placeOf_pick]
  refine pick_of (nodup_eraseDups' _) (fun h => ?_)
    (fun l₁ l₂ h₁ h₂ => hc.2 _ _ (mem_ls.1 h₁) (mem_ls.1 h₂)) (fun l => (hy l).trans mem_ls.symm)
  apply List.eq_nil_iff_forall_not_mem.2
  intro l hl
  exact hc.1 l (contains_none.1 h) (mem_ls.1 hl)

def placesL (ops : List Op) (L : List Inode) : Option (List (Inode × Loc)) :=
  L.foldr (fun f acc => acc.bind fun t =>
    (placeOf ops f).map fun x => match x with
      | none => t
      | some l => (f, l) :: t) (some [])

theorem placesOf_eq (ops : List Op) : placesOf ops = placesL ops (support ops) := rfl

theorem placesL_sound (ops : List Op) : ∀ (L : List Inode) (t : List (Inode × Loc)),
    placesL ops L = some t →
    (∀ f ∈ L, ∃ y, placeOf ops f = some y) ∧
    (∀ f l, (f, l) ∈ t ↔ f ∈ L ∧ placeOf ops f = some (some l)) ∧
    (t.map (·.1)).Sublist L
  | [], t, h => by
    simp only [placesL, List.foldr_nil, Option.some.injEq] at h
    subst h
    simp
  | f :: L, t, h => by
    have hc : placesL ops (f :: L) = (placesL ops L).bind fun t =>
        (placeOf ops f).map fun x => match x with
          | none => t
          | some l => (f, l) :: t := rfl
    rw [hc] at h
    cases hL : placesL ops L with
    | none => rw [hL] at h; cases h
    | some t' =>
      rw [hL] at h
      obtain ⟨ih1, ih2, ih3⟩ := placesL_sound ops L t' hL
      cases hf : placeOf ops f with
      | none => rw [hf] at h; cases h
      | some y =>
        rw [hf] at h
        refine ⟨fun g hg => ?_, ?_, ?_⟩
        · rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨y, hf⟩
          · exact ih1 g hg
        · cases y with
          | none =>
            simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
            subst h
            intro g l
            rw [ih2, List.mem_cons]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
            · rintro ⟨rfl | h1, h2⟩
              · rw [hf] at h2; cases h2
              · exact ⟨h1, h2⟩
          | some l₀ =>
            simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
            subst h
            intro g l
            rw [List.mem_cons, ih2, List.mem_cons, Prod.mk.injEq]
            constructor
            · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
              · exact ⟨Or.inl rfl, hf⟩
              · exact ⟨Or.inr h1, h2⟩
            · rintro ⟨rfl | h1, h2⟩
              · rw [hf] at h2; cases h2; exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨h1, h2⟩
        · cases y with
          | none =>
            simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
            subst h
            exact ih3.cons _
          | some l₀ =>
            simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
            subst h
            exact ih3.cons_cons _

theorem placesL_complete (ops : List Op) (tr : Tree) : ∀ (L : List Inode),
    (∀ f ∈ L, placeOf ops f = some (tr f)) →
    placesL ops L = some (L.filterMap fun f => (tr f).map (f, ·))
  | [], _ => rfl
  | f :: L, h => by
    have hc : placesL ops (f :: L) = (placesL ops L).bind fun t =>
        (placeOf ops f).map fun x => match x with
          | none => t
          | some l => (f, l) :: t := rfl
    rw [hc, placesL_complete ops tr L (fun g hg => h g (List.mem_cons_of_mem _ hg)),
      h f (List.mem_cons_self ..), List.filterMap_cons]
    cases tr f <;> rfl

theorem lookup_iff {t : List (Inode × Loc)} (hnd : (t.map (·.1)).Nodup) {f : Inode} {l : Loc} :
    t.lookup f = some l ↔ (f, l) ∈ t := by
  induction t with
  | nil => simp [List.lookup]
  | cons e t ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup, List.mem_cons, Prod.mk.injEq]
    by_cases hfa : f = a
    · subst hfa
      simp only [beq_self_eq_true, Option.some.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map.2 ⟨_, h, rfl⟩) hnd.1
    · have : (f == a) = false := by simp [hfa]
      simp only [this, hfa, false_and, false_or]
      exact ih hnd.2

/-! ### Growing the rooted set -/

def newOf (t : List (Inode × Loc)) (R : List Inode) : List Inode :=
  (t.filter fun e => !R.contains e.1 && match e.2.1 with
      | .root => true
      | .inode d => R.contains d).map (·.1)

theorem grow_succ (t : List (Inode × Loc)) (n : Nat) (R : List Inode) :
    grow t (n + 1) R = if (newOf t R).isEmpty then R else grow t n (R ++ newOf t R) := rfl

/-- The parent `p` is the root or in `R`. -/
def ParentIn (R : List Inode) : Parent → Prop
  | .root => True
  | .inode d => d ∈ R

theorem mem_newOf {t : List (Inode × Loc)} {R : List Inode} {f : Inode} :
    f ∈ newOf t R ↔ ∃ e ∈ t, e.1 = f ∧ f ∉ R ∧ ParentIn R e.2.1 := by
  have hce : ∀ a, R.contains a = false ↔ a ∉ R := fun a => by
    rw [← Bool.not_eq_true, List.contains_iff_mem]
  unfold newOf
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨g, p, nm⟩, he, rfl⟩
    rw [List.mem_filter] at he
    obtain ⟨he, hc⟩ := he
    cases p with
    | root =>
      simp only [Bool.and_true, Bool.not_eq_true', hce] at hc
      exact ⟨_, he, rfl, hc, trivial⟩
    | inode d =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', hce] at hc
      exact ⟨_, he, rfl, hc.1, List.contains_iff_mem.1 hc.2⟩
  · rintro ⟨⟨g, p, nm⟩, he, rfl, hR, hp⟩
    refine ⟨_, List.mem_filter.2 ⟨he, ?_⟩, rfl⟩
    cases p with
    | root =>
      simp only [Bool.and_true, Bool.not_eq_true', hce]
      exact hR
    | inode d =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', hce]
      exact ⟨hR, List.contains_iff_mem.2 hp⟩

theorem grow_rooted {t : List (Inode × Loc)} {tr : Tree} (hent : ∀ e ∈ t, tr e.1 = some e.2) :
    ∀ (n : Nat) (R : List Inode), (∀ f ∈ R, Rooted tr (.inode f)) →
      ∀ f ∈ grow t n R, Rooted tr (.inode f)
  | 0, _, hR => hR
  | n + 1, R, hR => by
    rw [grow_succ]
    split
    · exact hR
    · refine grow_rooted hent n _ (fun f hf => ?_)
      rcases List.mem_append.1 hf with hf | hf
      · exact hR f hf
      · obtain ⟨⟨g, p, nm⟩, he, rfl, -, hp⟩ := mem_newOf.1 hf
        refine .inode (hent _ he) ?_
        cases p with
        | root => exact .root
        | inode d => exact hR d hp

theorem grow_closed {t : List (Inode × Loc)} (hnd : (t.map (·.1)).Nodup) :
    ∀ (n : Nat) (R : List Inode), R.Nodup → R ⊆ t.map (·.1) → t.length < n + R.length →
      ∀ e ∈ t, ParentIn (grow t n R) e.2.1 → e.1 ∈ grow t n R
  | 0, R, hR, hsub, hlen, _, _, _ => by
    have := hR.length_le_of_subset hsub
    rw [List.length_map] at this
    omega
  | n + 1, R, hR, hsub, hlen, e, he, hp => by
    rw [grow_succ] at hp ⊢
    by_cases hemp : (newOf t R).isEmpty = true
    · simp only [hemp, ite_true] at hp ⊢
      apply Classical.byContradiction
      intro hn
      have : e.1 ∈ newOf t R := mem_newOf.2 ⟨e, he, rfl, hn, hp⟩
      rw [List.isEmpty_iff] at hemp
      rw [hemp] at this
      exact List.not_mem_nil this
    · simp only [hemp, Bool.false_eq_true, ite_false] at hp ⊢
      have hnew : (newOf t R).Nodup :=
        hnd.sublist ((List.filter_sublist).map _)
      refine grow_closed hnd n _ ?_ ?_ ?_ e he hp
      · refine List.nodup_append.2 ⟨hR, hnew, fun a ha b hb hab => ?_⟩
        subst hab
        obtain ⟨-, -, -, hn, -⟩ := mem_newOf.1 hb
        exact hn ha
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact hsub ha
        · obtain ⟨e', he', rfl, -⟩ := mem_newOf.1 ha
          exact List.mem_map.2 ⟨e', he', rfl⟩
      · have : 0 < (newOf t R).length := by
          cases h : newOf t R with
          | nil => rw [h] at hemp; exact absurd rfl hemp
          | cons => simp
        rw [List.length_append]
        omega

theorem rootedAll_of {t : List (Inode × Loc)} {tr : Tree} (hnd : (t.map (·.1)).Nodup)
    (hent : ∀ f l, tr f = some l → (f, l) ∈ t)
    (hroot : ∀ e ∈ t, Rooted tr (.inode e.1)) : rootedAll t = true := by
  unfold rootedAll
  simp only
  rw [List.all_eq_true]
  intro e he
  rw [List.contains_iff_mem]
  have hcl := grow_closed hnd (t.length + 1) [] List.nodup_nil
    (fun _ h => absurd h List.not_mem_nil) (by simp)
  have key : ∀ p, Rooted tr p → ParentIn (grow t (t.length + 1) []) p := by
    intro p hr
    induction hr with
    | root => trivial
    | @inode f p n hf _ ih => exact hcl (f, p, n) (hent _ _ hf) ih
  exact key _ (hroot e he)

theorem rooted_of_rootedAll {t : List (Inode × Loc)} {tr : Tree}
    (hent : ∀ e ∈ t, tr e.1 = some e.2) (h : rootedAll t = true) :
    ∀ e ∈ t, Rooted tr (.inode e.1) := by
  intro e he
  unfold rootedAll at h
  simp only at h
  have := List.contains_iff_mem.1 (List.all_eq_true.1 h e he)
  exact grow_rooted hent _ [] (fun _ h => absurd h List.not_mem_nil) _ this

theorem distinct_iff {t : List (Inode × Loc)} :
    distinctPlaces t = true ↔ ∀ e ∈ t, ∀ e' ∈ t, e.2 = e'.2 → e.1 = e'.1 := by
  unfold distinctPlaces
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · intro h e he e' he' heq
    rcases h e he e' he' with h | h
    · exact absurd heq h
    · exact h
  · intro h e he e' he'
    by_cases heq : e.2 = e'.2
    · exact Or.inr (h e he e' he' heq)
    · exact Or.inl heq

/-- The facts about the placed list shared by both directions. -/
theorem places_facts {ops : List Op} {t : List (Inode × Loc)} (h : placesOf ops = some t) :
    (t.map (·.1)).Nodup ∧ (∀ f, CleanAt ops f) ∧
    (∀ f l, ofList t f = some l ↔ Alive ops f (some l)) ∧
    (∀ f l, ofList t f = some l ↔ (f, l) ∈ t) := by
  rw [placesOf_eq] at h
  obtain ⟨h1, h2, h3⟩ := placesL_sound ops _ t h
  have hnd := h3.nodup (nodup_support ops)
  have hcl : ∀ f, CleanAt ops f ∧ ∀ l, (f, l) ∈ t ↔ Alive ops f (some l) := by
    intro f
    by_cases hf : f ∈ support ops
    · obtain ⟨y, hy⟩ := h1 f hf
      obtain ⟨hc, hy'⟩ := placeOf_eq hy
      refine ⟨hc, fun l => ?_⟩
      rw [h2, hy, Option.some.injEq]
      exact ⟨fun h => (hy' l).1 h.2, fun h => ⟨hf, (hy' l).2 h⟩⟩
    · have hno : ∀ x, ¬ Alive ops f x := fun x ha => hf (alive_support ha)
      refine ⟨⟨fun l h => absurd h (hno _), fun l _ h => absurd h (hno _)⟩, fun l => ?_⟩
      rw [h2]
      exact ⟨fun h => absurd h.1 hf, fun h => absurd h (hno _)⟩
  have hlk : ∀ f l, ofList t f = some l ↔ (f, l) ∈ t := fun f l => lookup_iff hnd
  exact ⟨hnd, fun f => (hcl f).1, fun f l => (hlk f l).trans ((hcl f).2 l), hlk⟩

end FlattenProof

open FlattenProof Mochi.Tree.Proof

theorem flatten_sound {s : TSnap} {t : List (Inode × Loc)} (h : flatten s = some t) :
    TreeDenotes s.ops (ofList t) ∧ (t.map (·.1)).Nodup := by
  unfold flatten at h
  cases hp : placesOf s.ops with
  | none => rw [hp] at h; cases h
  | some t' =>
    rw [hp, Option.bind_some] at h
    by_cases hc : (rootedAll t' && distinctPlaces t') = true
    · rw [ite_eq_left hc, Option.some.injEq] at h
      subst h
      rw [Bool.and_eq_true] at hc
      obtain ⟨hnd, hcl, flat, hlk⟩ := places_facts hp
      have hent : ∀ e ∈ t', ofList t' e.1 = some e.2 := fun e he => (hlk _ _).2 he
      have hroot := rooted_of_rootedAll hent hc.1
      have hroot' : ∀ f l, Alive s.ops f (some l) → Rooted (ofList t') (.inode f) :=
        fun f l ha => hroot (f, l) ((hlk _ _).1 ((flat _ _).2 ha))
      refine ⟨⟨fun f l => (hcl f).1 l, fun f => (hcl f).2, flat, ?_, ?_, ?_⟩, hnd⟩
      · intro f d n ha
        have hf := (flat _ _).2 ha
        cases hroot' f _ ha with
        | inode hf' hr =>
          rw [hf] at hf'
          cases hf'
          cases hr with
          | inode hd _ => exact ⟨_, (flat _ _).1 hd⟩
      · intro f g l hf hg
        exact distinct_iff.1 hc.2 (f, l) ((hlk _ _).1 ((flat _ _).2 hf))
          (g, l) ((hlk _ _).1 ((flat _ _).2 hg)) rfl
      · intro f hcy
        obtain ⟨d, n, hal, -⟩ := reach_head hcy
        exact rooted_acyclic flat (hroot' f _ hal) f rfl hcy
    · rw [ite_eq_right hc] at h; cases h

theorem flatten_complete {s : TSnap} {tr : Tree} (h : TreeDenotes s.ops tr) :
    ∃ t, flatten s = some t ∧ ofList t = tr := by
  obtain ⟨hzf, hpar, flat, hzd, hdup, hnc⟩ := h
  have hpl : ∀ f, placeOf s.ops f = some (tr f) := fun f =>
    placeOf_of ⟨hzf f, hpar f⟩ (flat f)
  have hp : placesOf s.ops = some ((support s.ops).filterMap fun f => (tr f).map (f, ·)) := by
    rw [placesOf_eq]
    exact placesL_complete _ _ _ (fun f _ => hpl f)
  obtain ⟨hnd, -, flat', hlk⟩ := places_facts hp
  have heq : ofList ((support s.ops).filterMap fun f => (tr f).map (f, ·)) = tr :=
    funext fun f => Option.ext fun l => (flat' f l).trans (flat f l).symm
  refine ⟨_, ?_, heq⟩
  have hent : ∀ f l, tr f = some l → (f, l) ∈ (support s.ops).filterMap fun f => (tr f).map (f, ·) :=
    fun f l h => (hlk f l).1 (by rw [heq]; exact h)
  have hent' : ∀ e ∈ (support s.ops).filterMap (fun f => (tr f).map (f, ·)), tr e.1 = some e.2 :=
    fun e he => by rw [← heq]; exact (hlk _ _).2 he
  have hmem : ∀ g l, Alive s.ops g (some l) → g ∈ s.ops.map Op.inode := by
    intro g l ha
    obtain ⟨m, hm, hi, -⟩ := alive_iff.1 ha
    exact List.mem_map.2 ⟨m, hm, hi⟩
  have hroot : ∀ e ∈ (support s.ops).filterMap (fun f => (tr f).map (f, ·)),
      Rooted tr (.inode e.1) := by
    intro e he
    have hf := hent' e he
    refine rooted_of flat (fun f d n hfd => ?_) hnc _ (s.ops.map Op.inode) e.1 (Nat.le_refl _)
      ⟨_, hf⟩ ?_
    · obtain ⟨l', hl'⟩ := hzd f d n ((flat _ _).1 hfd)
      exact ⟨l', (flat _ _).2 hl'⟩
    · rintro g (rfl | hg)
      · exact hmem _ _ ((flat _ _).1 hf)
      · obtain ⟨c, n, hc⟩ := reach_last hg
        obtain ⟨l', hl'⟩ := hzd c g n hc
        exact hmem g l' hl'
  unfold flatten
  rw [hp, Option.bind_some, ite_eq_left]
  rw [Bool.and_eq_true]
  refine ⟨rootedAll_of hnd hent hroot, distinct_iff.2 ?_⟩
  intro e he e' he' h2
  have h1 := hent' e he
  have h1' := hent' e' he'
  rw [h2] at h1
  exact hdup _ _ _ ((flat _ _).1 h1) ((flat _ _).1 h1')

end Mochi.Impl.TreeK
