import Mochi.Impl.TreeSnap
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Tree flattening with hash maps

`TreeK.flatten` (the reference, `TreeSnap.lean`) is quadratic: `support`
deduplicates with `eraseDups`, `aliveTargets'` filters every op for each
inode, `grow` tests membership in a list, and `distinctPlaces` compares all
pairs. `flattenF` computes the same thing with hash maps and sets, and
`flatten_eq_flattenF` proves it equal; the `csimp` theorem makes compiled code
use it, so every theorem about `flatten` holds unchanged.
-/

namespace Mochi.Impl.TreeK

open Mochi.Tree

instance : Hashable Parent where
  hash
    | .root => 0
    | .inode d => mixHash 1 (hash d)

/-! ## Deduplication -/

/-- `eraseDups` in linear time. -/
def dedupN (seen : Std.HashSet Nat) : List Nat → List Nat
  | [] => []
  | a :: l => if seen.contains a then dedupN seen l else a :: dedupN (seen.insert a) l

theorem dedupN_eq (l : List Nat) : ∀ seen : Std.HashSet Nat,
    dedupN seen l = (l.filter fun x => !seen.contains x).eraseDups := by
  induction l with
  | nil => intro seen; simp [dedupN]
  | cons a l ih =>
    intro seen
    simp only [dedupN, List.filter_cons]
    by_cases ha : seen.contains a
    · simp [ha, ih]
    · have ha' : seen.contains a = false := by simpa using ha
      simp only [ha', Bool.not_false, if_true, List.eraseDups_cons, ih, List.filter_filter,
        Bool.false_eq_true, ite_false]
      congr 2
      apply List.filter_congr
      intro x _
      rw [Std.HashSet.contains_insert]
      cases h : seen.contains x <;> cases h' : (x == a) <;> simp_all [beq_iff_eq] <;>
        exact fun e => h' e.symm

theorem support_eq (ops : List Op) : support ops = dedupN ∅ (ops.map Op.inode) := by
  rw [dedupN_eq]
  have : ∀ l : List Nat, l.filter (fun _ => true) = l := fun l => List.filter_eq_self.2 (by simp)
  simp [support, this]

/-! ## Ops grouped by inode -/

/-- Each inode's ops, in order. -/
def groups (ops : List Op) : Std.HashMap Inode (List Op) :=
  ops.foldr (fun o m => m.insert o.inode (o :: m.getD o.inode [])) ∅

theorem groups_get (ops : List Op) (f : Inode) : (groups ops).getD f [] = ops.filter (·.inode == f) := by
  induction ops with
  | nil => simp [groups]
  | cons o ops ih =>
    simp only [groups, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : o.inode = f
    · subst h; simp [ih]
    · have : (o.inode == f) = false := by simpa using h
      simp [this, h, ih]

/-- The alive targets of `f`: its ops that no op of the group saw.

ONE implementation, shared: `groupPlace` in TreePlacesCache carried its own copy of this
body, so the memo cache's path and the flattening's path each had the same scan written out
separately. They now call this, which is what keeps `groupPlace_eq` an `rfl`.

DO NOT REPLACE THE SCAN WITH A SET. It is the obvious move and it is 6x SLOWER, measured.
A profiler put `List.elem` under `aliveTargetsF` at 17.6% of a landing's plan on a copy of
production -- reached through `placeOfF` <- `placesOfF` <- `flattenF` <- `viewLiveRd` --
with another ~23% in the allocation it drives, which reads like an invitation to precompute
`∃ b ∈ gr, o.id ∈ b.past` as membership in the union of the group's pasts. Tried, on one
tree, same store, same base, three landings each: the list scan plans in 13,475/14,865/
14,513 ms and the hash-set union in 81,783/87,201/88,960 ms.
Why: `gr.any (hb o ·)` early-exits TWICE -- `any` stops at the first op that saw `o`, and
`List.contains` stops at the first matching id -- and since `past` is built newest first
(SPEED-tree-past-shared-tail) the matching id is usually near the head, so the expected walk
is short. Building the union has no early exit at all and unconditionally pays
sum over b of |b.past| hash insertions, over pasts that run to thousands of ids.
The 17.6% is a cheap thing done very often, not an expensive thing worth precomputing. If
this is ever worth attacking again, it has to be across calls (the placement memo beside it
in TreePlacesCache) rather than inside one. -/
def aliveTargetsOf (gr : List Op) : List (Option Loc) :=
  gr.filterMap fun o => if gr.any (hb o ·) then none else some o.effect

def aliveTargetsF (G : Std.HashMap Inode (List Op)) (f : Inode) : List (Option Loc) :=
  aliveTargetsOf (G.getD f [])

def placeOfF (G : Std.HashMap Inode (List Op)) (f : Inode) : Option (Option Loc) :=
  let xs := aliveTargetsF G f
  let ls := (xs.filterMap id).eraseDups
  if xs.contains none && !ls.isEmpty then none
  else match ls with
    | [] => some none
    | [l] => some (some l)
    | _ => none

def placesOfF (ops : List Op) : Option (List (Inode × Loc)) :=
  let G := groups ops
  (dedupN ∅ (ops.map Op.inode)).foldr (fun f acc => acc.bind fun t =>
    (placeOfF G f).map fun x => match x with
      | none => t
      | some l => (f, l) :: t) (some [])

theorem aliveTargetsF_eq (ops : List Op) (f : Inode) : aliveTargetsF (groups ops) f = aliveTargets' ops f := by
  simp only [aliveTargetsF, aliveTargetsOf, aliveTargets', groups_get]

theorem placeOfF_eq (ops : List Op) (f : Inode) : placeOfF (groups ops) f = placeOf ops f := by
  unfold placeOfF placeOf
  rw [aliveTargetsF_eq]
  rfl

theorem placesOfF_eq (ops : List Op) : placesOfF ops = placesOf ops := by
  unfold placesOfF placesOf
  rw [← support_eq]
  simp only [placeOfF_eq]
  rfl

/-! ## Rootedness with a hash set -/

def growS (t : List (Inode × Loc)) : Nat → Std.HashSet Inode → Std.HashSet Inode
  | 0, S => S
  | n + 1, S =>
    let new := (t.filter fun e => !S.contains e.1 && match e.2.1 with
      | .root => true
      | .inode d => S.contains d).map (·.1)
    if new.isEmpty then S else growS t n (S.insertMany new)

theorem growS_eq (t : List (Inode × Loc)) : ∀ (n : Nat) (S : Std.HashSet Inode) (R : List Inode),
    (∀ x, S.contains x = R.contains x) → ∀ x, (growS t n S).contains x = (grow t n R).contains x
  | 0, S, R, h, x => h x
  | n + 1, S, R, h, x => by
    have hf : (t.filter fun e => !S.contains e.1 && match e.2.1 with
        | .root => true
        | .inode d => S.contains d) =
        (t.filter fun e => !R.contains e.1 && match e.2.1 with
        | .root => true
        | .inode d => R.contains d) := by
      apply List.filter_congr; intro e _
      cases e.2.1 <;> simp [h]
    simp only [growS, grow, hf]
    split <;> split
    · exact h x
    · rename_i h1 h2; exact absurd h1 h2
    · rename_i h1 h2; exact absurd h2 h1
    · apply growS_eq t n
      intro y
      rw [Std.HashSet.contains_insertMany_list, h, List.contains_append]
      rfl

def rootedAllF (t : List (Inode × Loc)) : Bool :=
  let S := growS t (t.length + 1) ∅
  t.all fun e => S.contains e.1

theorem rootedAllF_eq (t : List (Inode × Loc)) : rootedAllF t = rootedAll t := by
  unfold rootedAllF rootedAll
  have h := growS_eq t (t.length + 1) ∅ [] (by intro x; simp)
  simp only [h]

/-! ## Distinct places in one pass -/

instance : Hashable Loc := inferInstanceAs (Hashable (Parent × Name))

def distinctGo : List (Inode × Loc) → Std.HashMap Loc Inode → Bool
  | [], _ => true
  | e :: r, m =>
    match m[e.2]? with
    | some f => f == e.1 && distinctGo r m
    | none => distinctGo r (m.insert e.2 e.1)

def distinctF (t : List (Inode × Loc)) : Bool := distinctGo t ∅

/-- Pairwise: entries at the same place are the same inode. -/
def distinctP : List (Inode × Loc) → Prop
  | [] => True
  | e :: r => (∀ e' ∈ r, e.2 = e'.2 → e.1 = e'.1) ∧ distinctP r

theorem distinctGo_iff : ∀ (t : List (Inode × Loc)) (m : Std.HashMap Loc Inode),
    distinctGo t m = true ↔ (∀ e ∈ t, ∀ f, m[e.2]? = some f → f = e.1) ∧ distinctP t
  | [], m => by simp [distinctGo, distinctP]
  | e :: r, m => by
    simp only [distinctGo, distinctP, List.mem_cons, forall_eq_or_imp]
    cases hm : m[e.2]? with
    | none =>
      rw [distinctGo_iff r (m.insert e.2 e.1)]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun f hf => ?_, fun e' he' f hf => ?_⟩, fun e' he' hl => ?_, h2⟩
        · cases hf
        · have := h1 e' he' f
          rw [Std.HashMap.getElem?_insert] at this
          by_cases hl : e.2 = e'.2
          · rw [← hl, hm] at hf; cases hf
          · have hb : (e.2 == e'.2) = false := by simpa using hl
            simp only [hb, Bool.false_eq_true, ite_false] at this
            exact this hf
        · have := h1 e' he' e.1
          rw [Std.HashMap.getElem?_insert] at this
          simp only [hl, beq_self_eq_true, ite_true] at this
          simpa using this
      · rintro ⟨⟨-, h1⟩, h2, h3⟩
        refine ⟨fun e' he' f hf => ?_, h3⟩
        rw [Std.HashMap.getElem?_insert] at hf
        by_cases hl : e.2 = e'.2
        · simp only [hl, beq_self_eq_true, ite_true, Option.some.injEq] at hf
          subst hf; exact h2 e' he' hl
        · have hb : (e.2 == e'.2) = false := by simpa using hl
          simp only [hb, Bool.false_eq_true, ite_false] at hf
          exact h1 e' he' f hf
    | some f =>
      rw [Bool.and_eq_true, distinctGo_iff r m, beq_iff_eq]
      constructor
      · rintro ⟨rfl, h1, h2⟩
        refine ⟨⟨fun g hg => by cases hg; rfl, h1⟩, fun e' he' hl => ?_, h2⟩
        exact h1 e' he' _ (by rw [← hl]; exact hm)
      · rintro ⟨⟨h0, h1⟩, -, h3⟩
        exact ⟨h0 f rfl, h1, h3⟩

theorem distinctPlaces_iff (t : List (Inode × Loc)) :
    distinctPlaces t = true ↔ ∀ e ∈ t, ∀ e' ∈ t, e.2 = e'.2 → e.1 = e'.1 := by
  simp only [distinctPlaces, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · intro h e he e' he' hl
    rcases h e he e' he' with h | h
    · exact absurd hl h
    · exact h
  · intro h e he e' he'
    by_cases hl : e.2 = e'.2
    · exact Or.inr (h e he e' he' hl)
    · exact Or.inl hl

theorem distinctP_iff : ∀ t : List (Inode × Loc),
    distinctP t ↔ ∀ e ∈ t, ∀ e' ∈ t, e.2 = e'.2 → e.1 = e'.1
  | [] => by simp [distinctP]
  | e :: r => by
    simp only [distinctP, distinctP_iff r, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun _ => trivial, h1⟩, fun e' he' => ⟨fun hl => (h1 e' he' hl.symm).symm, h2 e' he'⟩⟩
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, fun e' he' => (h2 e' he').2⟩

theorem distinctF_eq (t : List (Inode × Loc)) : distinctF t = distinctPlaces t := by
  apply Bool.eq_iff_iff.2
  rw [distinctF, distinctGo_iff, distinctPlaces_iff, ← distinctP_iff]
  simp

/-! ## Flattening -/

def flattenF (s : TSnap) : Option (List (Inode × Loc)) :=
  (placesOfF s.ops).bind fun t => if rootedAllF t && distinctF t then some t else none

theorem flatten_eq_flattenF (s : TSnap) : flatten s = flattenF s := by
  simp only [flatten, flattenF, placesOfF_eq, rootedAllF_eq, distinctF_eq]

@[csimp] theorem flatten_csimp : @flatten = @flattenF := by
  funext s; exact flatten_eq_flattenF s

end Mochi.Impl.TreeK
