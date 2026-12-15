import Mochi.Git.Import

/-!
# The hash-map export's maps agree with the semantics

`liveMap`, `childMap`, `kindMap`, `dataMap` and `dedup` compute what
`Tree.run … |>.live`, `childrenIn`, `kindOf`, `List.lookup` and `eraseDups`
compute. Used by `exportFast_eq` in `Lens.lean`.
-/

namespace Mochi.Git
open Tree

theorem liveMap_get_aux (ops : List Op) : ∀ (m : Std.HashMap Inode Loc) (s : State),
    (∀ f, m[f]? = s.live f) → ∀ f,
    (ops.foldl (fun m o => match o.effect with
      | some l => m.insert o.inode l
      | none => m.erase o.inode) m)[f]? = (run ops s).live f := by
  induction ops with
  | nil => intro m s h f; exact h f
  | cons o ops ih =>
    intro m s h f
    apply ih
    intro g
    simp only [State.live, step]
    split
    · rename_i l hl
      rw [Std.HashMap.getElem?_insert]
      by_cases hg : g = o.inode
      · subst hg; simp [hl]
      · have : (o.inode == g) = false := by simp; exact Ne.symm hg
        rw [this]; simp only [hg, ite_false, Bool.false_eq_true]; exact h g
    · rename_i hl
      rw [Std.HashMap.getElem?_erase]
      by_cases hg : g = o.inode
      · subst hg; simp [hl]
      · have : (o.inode == g) = false := by simp; exact Ne.symm hg
        rw [this]; simp only [hg, ite_false, Bool.false_eq_true]; exact h g

theorem liveMap_get (ops : List Op) (f : Inode) : (liveMap ops)[f]? = (run ops State.empty).live f :=
  liveMap_get_aux ops ∅ State.empty (by intro f; simp [State.live, State.empty]) f

theorem childMap_get (t : Std.HashMap Inode Loc) (sup : List Inode) (p : Parent) :
    (childMap t sup)[p]?.getD [] = childrenIn (fun f => t[f]?) sup p := by
  induction sup with
  | nil => simp [childMap, childrenIn]
  | cons f sup ih =>
    simp only [childMap, List.foldr_cons] at ih ⊢
    simp only [childrenIn, List.filterMap_cons] at ih ⊢
    split
    · rename_i q n hq
      rw [Std.HashMap.getElem?_alter]
      by_cases hp : q = p
      · subst hp; simp [hq, ih]
      · have : (q == p) = false := by simp; exact hp
        simp [this, hp, hq, ih]
    · rename_i hq
      simp [hq, ih]

theorem kindMap_get (ops : List Op) (f : Inode) : (kindMap ops)[f]? = kindOf ops f := by
  induction ops with
  | nil => simp [kindMap, kindOf]
  | cons o ops ih =>
    simp only [kindMap, kindOf, List.foldr_cons, List.findSome?_cons] at ih ⊢
    cases hr : o.raw with
    | mk p n k =>
      simp only [hr]
      rw [Std.HashMap.getElem?_insert]
      by_cases hf : o.id = f
      · simp [hf]
      · have : (o.id == f) = false := by simp; exact hf
        simp [this, hf, ih]
    | mv => simp [ih]
    | rm => simp [ih]
    | chmod => simp [ih]

theorem dataMap_get (d : List (Inode × Bytes × Content)) (f : Inode) :
    (dataMap d)[f]? = List.lookup f d := by
  induction d with
  | nil => simp [dataMap]
  | cons e d ih =>
    obtain ⟨g, x⟩ := e
    simp only [dataMap, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, List.lookup_cons]
    by_cases hf : g = f
    · subst hf; simp
    · have : (g == f) = false := by simp; exact hf
      have h2 : (f == g) = false := by simp; exact Ne.symm hf
      simp [this, h2, ih]

theorem dedup_eq (l : List Nat) : ∀ seen : Std.HashSet Nat,
    dedup seen l = (l.filter fun x => !seen.contains x).eraseDups := by
  induction l with
  | nil => intro seen; simp [dedup]
  | cons a l ih =>
    intro seen
    simp only [dedup, List.filter_cons]
    by_cases ha : seen.contains a
    · simp [ha, ih]
    · have ha' : seen.contains a = false := by simpa using ha
      simp only [ha', Bool.not_false, ite_true, List.eraseDups_cons, ih, List.filter_filter,
        Bool.false_eq_true, ite_false]
      congr 2
      apply List.filter_congr
      intro x _
      rw [Std.HashSet.contains_insert]
      cases h : seen.contains x <;> cases h' : (x == a) <;> simp_all [beq_iff_eq] <;> exact fun e => h' e.symm

end Mochi.Git
