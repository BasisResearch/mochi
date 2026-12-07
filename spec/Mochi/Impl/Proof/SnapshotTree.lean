import Mochi.Impl.WorkspaceDefs
import Mochi.Impl.Proof.SnapshotList

/-!
# Tree facts for the snapshot proof

* `pathOf` depends only on lookups, is monotone in its fuel, and succeeds
  with fuel `t.length + 1` on every entry of a tree that passes
  `rootedAll` (`rootedAll_pathOf`); on a tree with distinct places it is
  injective (`pathOf_inj`).
* A *path assignment* (inode, place, path, with each path its parent's path
  plus its name, inodes and paths distinct) gives a clean candidate graph as
  soon as the alive places are exactly the assigned ones
  (`treeDenotes_of_assign`).
* Alive candidates after appending ops that saw everything
  (`alive_append_*`).
-/

namespace Mochi.Impl.SnapTree

open Mochi.Tree Mochi.Impl.TreeK Mochi.Impl.SnapList

abbrev TL := List (Inode × Loc)

/-! ## `pathOf` -/

theorem pathOf_root (t : TL) : ∀ n, pathOf t n .root = some []
  | 0 => rfl
  | _ + 1 => rfl

theorem pathOf_zero {t : TL} {f : Inode} : pathOf t 0 (.inode f) = none := rfl

theorem pathOf_inode_succ {t : TL} {n : Nat} {f : Inode} {ps : List String} :
    pathOf t (n + 1) (.inode f) = some ps ↔
      ∃ par nm pps, t.lookup f = some (par, nm) ∧ pathOf t n par = some pps ∧ ps = pps ++ [nm] := by
  cases h : t.lookup f with
  | none => simp [pathOf, h]
  | some x =>
    obtain ⟨par, nm⟩ := x
    cases h' : pathOf t n par with
    | none => simp [pathOf, h, h']
    | some pps =>
      simp only [pathOf, h]
      simp only [Option.bind_eq_bind, Option.bind_some, h', Option.pure_def, Option.some.injEq]
      constructor
      · intro e; exact ⟨par, nm, pps, rfl, h', e.symm⟩
      · rintro ⟨_, _, _, he, hp, rfl⟩
        cases he; rw [h'] at hp; cases hp; rfl

theorem pathOf_congr {t t' : TL} (h : ∀ f, t.lookup f = t'.lookup f) :
    ∀ n p, pathOf t n p = pathOf t' n p
  | 0, .root => rfl
  | 0, .inode _ => rfl
  | _ + 1, .root => rfl
  | n + 1, .inode f => by
    simp only [pathOf, h f]
    cases t'.lookup f with
    | none => rfl
    | some x => simp only [Option.bind_eq_bind, Option.bind_some]; rw [pathOf_congr h n x.1]

theorem pathOf_succ {t : TL} : ∀ {n p ps}, pathOf t n p = some ps → pathOf t (n + 1) p = some ps
  | _, .root, _, h => by rw [pathOf_root] at h ⊢; exact h
  | 0, .inode _, _, h => by simp [pathOf] at h
  | n + 1, .inode f, ps, h => by
    obtain ⟨par, nm, pps, hl, hp, rfl⟩ := pathOf_inode_succ.1 h
    exact pathOf_inode_succ.2 ⟨par, nm, pps, hl, pathOf_succ hp, rfl⟩

theorem pathOf_mono {t : TL} {n m p ps} (hnm : n ≤ m) (h : pathOf t n p = some ps) :
    pathOf t m p = some ps := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact pathOf_succ ih

theorem pathOf_unique {t : TL} {n m p a b} (ha : pathOf t n p = some a) (hb : pathOf t m p = some b) :
    a = b := by
  have h1 := pathOf_mono (Nat.le_max_left n m) ha
  have h2 := pathOf_mono (Nat.le_max_right n m) hb
  rw [h1] at h2; exact Option.some.inj h2

theorem pathOf_ne_nil {t : TL} {n f ps} (h : pathOf t n (.inode f) = some ps) : ps ≠ [] := by
  cases n with
  | zero => simp [pathOf] at h
  | succ n =>
    obtain ⟨_, _, _, _, _, rfl⟩ := pathOf_inode_succ.1 h
    simp

theorem pathOf_lookup {t : TL} {n f ps} (h : pathOf t n (.inode f) = some ps) :
    ∃ l, t.lookup f = some l := by
  cases n with
  | zero => simp [pathOf] at h
  | succ n =>
    obtain ⟨par, nm, _, hl, _, _⟩ := pathOf_inode_succ.1 h
    exact ⟨_, hl⟩

theorem grow_pathOf {t : TL} (hn : (t.map (·.1)).Nodup) :
    ∀ n R m, (∀ f ∈ R, ∃ ps, pathOf t m (.inode f) = some ps) →
      ∀ f ∈ grow t n R, ∃ ps, pathOf t (m + n) (.inode f) = some ps
  | 0, R, m, h, f, hf => h f hf
  | n + 1, R, m, h, f, hf => by
    simp only [grow] at hf
    split at hf
    · obtain ⟨ps, hps⟩ := h f hf
      exact ⟨ps, pathOf_mono (by omega) hps⟩
    · have h' : ∀ g ∈ R ++ (t.filter fun e => !R.contains e.1 && match e.2.1 with
          | .root => true
          | .inode d => R.contains d).map (·.1), ∃ ps, pathOf t (m + 1) (.inode g) = some ps := by
        intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · obtain ⟨ps, hps⟩ := h g hg
          exact ⟨ps, pathOf_succ hps⟩
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
          obtain ⟨he, hc⟩ := List.mem_filter.1 he
          obtain ⟨g, par, nm⟩ := e
          have hl : t.lookup g = some (par, nm) := lookup_of_mem hn he
          simp only [Bool.and_eq_true] at hc
          cases par with
          | root => exact ⟨[] ++ [nm], pathOf_inode_succ.2 ⟨_, _, _, hl, pathOf_root t m, rfl⟩⟩
          | inode d =>
            have hd : d ∈ R := by simpa using hc.2
            obtain ⟨ps, hps⟩ := h d hd
            exact ⟨ps ++ [nm], pathOf_inode_succ.2 ⟨_, _, _, hl, hps, rfl⟩⟩
      obtain ⟨ps, hps⟩ := grow_pathOf hn n _ (m + 1) h' f hf
      exact ⟨ps, by rw [show m + (n + 1) = m + 1 + n by omega]; exact hps⟩

theorem rootedAll_pathOf {t : TL} (hn : (t.map (·.1)).Nodup) (hr : rootedAll t = true) :
    ∀ e ∈ t, ∃ ps, pathOf t (t.length + 1) (.inode e.1) = some ps := by
  intro e he
  simp only [rootedAll, List.all_eq_true] at hr
  have := grow_pathOf hn (t.length + 1) [] 0 (by simp) e.1 (by simpa using hr e he)
  simpa using this

theorem pathOf_inj {t : TL} (hn : (t.map (·.1)).Nodup) (hd : distinctPlaces t = true) :
    ∀ {n m f g ps}, pathOf t n (.inode f) = some ps → pathOf t m (.inode g) = some ps → f = g
  | 0, _, _, _, _, h, _ => by simp [pathOf] at h
  | _ + 1, 0, _, _, _, _, h => by simp [pathOf] at h
  | n + 1, m + 1, f, g, ps, h1, h2 => by
    obtain ⟨p1, n1, q1, hl1, hp1, rfl⟩ := pathOf_inode_succ.1 h1
    obtain ⟨p2, n2, q2, hl2, hp2, he⟩ := pathOf_inode_succ.1 h2
    obtain ⟨rfl, hn12⟩ := List.append_inj' he rfl
    cases hn12
    have hpar : p1 = p2 := by
      cases p1 with
      | root =>
        cases p2 with
        | root => rfl
        | inode d => rw [pathOf_root] at hp1; cases hp1; exact absurd hp2 (by
            intro h; exact pathOf_ne_nil h rfl)
      | inode d1 =>
        cases p2 with
        | root => rw [pathOf_root] at hp2; cases hp2; exact absurd (pathOf_ne_nil hp1 rfl) id
        | inode d2 => rw [pathOf_inj hn hd hp1 hp2]
    subst hpar
    have m1 := mem_of_lookup hl1
    have m2 := mem_of_lookup hl2
    simp only [distinctPlaces, List.all_eq_true] at hd
    have := hd _ m1 _ m2
    simpa using this

/-! ## Path assignments -/

/-- Inode, place, path. -/
abbrev Ent := Inode × Loc × List String

/-- The path of a parent under an assignment. -/
def PPath (ents : List Ent) : Parent → List String → Prop
  | .root, ps => ps = []
  | .inode d, ps => ∃ l, (d, l, ps) ∈ ents

structure PathAssign (ents : List Ent) : Prop where
  inode_nodup : (ents.map (·.1)).Nodup
  path_nodup : (ents.map (·.2.2)).Nodup
  parent : ∀ e ∈ ents, ∃ pps, PPath ents e.2.1.1 pps ∧ e.2.2 = pps ++ [e.2.1.2]

def entsTree (ents : List Ent) : TL := ents.map fun e => (e.1, e.2.1)

namespace PathAssign

variable {ents : List Ent} (hp : PathAssign ents)
include hp

theorem uniq {f : Inode} {l₁ l₂ : Loc} {p₁ p₂ : List String} (h₁ : (f, l₁, p₁) ∈ ents)
    (h₂ : (f, l₂, p₂) ∈ ents) : l₁ = l₂ ∧ p₁ = p₂ := by
  have := nodup_map_inj hp.inode_nodup h₁ h₂ rfl
  cases this; exact ⟨rfl, rfl⟩

theorem uniq_path {f g : Inode} {l₁ l₂ : Loc} {p : List String} (h₁ : (f, l₁, p) ∈ ents)
    (h₂ : (g, l₂, p) ∈ ents) : f = g := by
  have := nodup_map_inj hp.path_nodup h₁ h₂ rfl
  cases this; rfl

theorem tree_nodup : ((entsTree ents).map (·.1)).Nodup := by
  simpa [entsTree, Function.comp_def] using hp.inode_nodup

theorem lookup_iff {f : Inode} {l : Loc} :
    (entsTree ents).lookup f = some l ↔ ∃ ps, (f, l, ps) ∈ ents := by
  constructor
  · intro h
    obtain ⟨e, he, hee⟩ := List.mem_map.1 (mem_of_lookup h)
    cases hee
    exact ⟨e.2.2, he⟩
  · rintro ⟨ps, h⟩
    exact lookup_of_mem hp.tree_nodup (List.mem_map.2 ⟨_, h, rfl⟩)

theorem pathOf_eq : ∀ {n f ps}, pathOf (entsTree ents) n (.inode f) = some ps → ∃ l, (f, l, ps) ∈ ents
  | 0, _, _, h => by simp [pathOf] at h
  | n + 1, f, ps, h => by
    obtain ⟨par, nm, pps, hl, hpp, rfl⟩ := pathOf_inode_succ.1 h
    obtain ⟨ps', hm⟩ := (hp.lookup_iff).1 hl
    obtain ⟨qq, hq, he⟩ := hp.parent _ hm
    refine ⟨(par, nm), ?_⟩
    have : qq = pps := by
      cases par with
      | root => rw [pathOf_root] at hpp; cases hpp; exact hq
      | inode d =>
        obtain ⟨l, hdl⟩ := hq
        obtain ⟨l', hdl'⟩ := pathOf_eq hpp
        exact (hp.uniq hdl hdl').2
    simp only at he
    rw [this] at he
    rwa [he] at hm

theorem pathOf_some : ∀ {f l ps}, (f, l, ps) ∈ ents → pathOf (entsTree ents) ps.length (.inode f) = some ps := by
  intro f l ps h
  -- strong induction on the path length
  induction hlen : ps.length using Nat.strongRecOn generalizing f l ps with
  | _ k ih =>
    obtain ⟨pps, hq, he⟩ := hp.parent _ h
    simp only at he hq
    subst he
    have hl : (entsTree ents).lookup f = some l := (hp.lookup_iff).2 ⟨_, h⟩
    obtain ⟨par, nm⟩ := l
    simp only [List.length_append, List.length_singleton] at hlen
    subst hlen
    refine pathOf_inode_succ.2 ⟨par, nm, pps, hl, ?_, rfl⟩
    cases par with
    | root => rw [pathOf_root]; simp only [PPath] at hq; rw [hq]
    | inode d =>
      obtain ⟨l', hd⟩ := hq
      exact ih pps.length (by omega) hd rfl

theorem reach_lt {ops : List Op} (ha : ∀ f l, Alive ops f (some l) ↔ ∃ ps, (f, l, ps) ∈ ents) :
    ∀ {a b}, Reach ops a b → ∃ la pa lb pb, (a, la, pa) ∈ ents ∧ (b, lb, pb) ∈ ents ∧ pb.length < pa.length := by
  intro a b h
  induction h with
  | @edge f d n hal =>
    obtain ⟨ps, hm⟩ := (ha _ _).1 hal
    obtain ⟨pps, hq, he⟩ := hp.parent _ hm
    obtain ⟨l', hd⟩ := hq
    exact ⟨_, _, _, _, hm, hd, by simp only at he; rw [he]; simp⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨la, pa, lb, pb, h1, h2, hlt⟩ := ih1
    obtain ⟨lb', pb', lc, pc, h2', h3, hlt'⟩ := ih2
    have := (hp.uniq h2 h2').2
    subst this
    exact ⟨_, _, _, _, h1, h3, by omega⟩

end PathAssign

theorem treeDenotes_of_assign {ops : List Op} {ents : List Ent} (hp : PathAssign ents)
    (hz : ∀ f l, Alive ops f none → ¬ Alive ops f (some l))
    (ha : ∀ f l, Alive ops f (some l) ↔ ∃ ps, (f, l, ps) ∈ ents) :
    TreeDenotes ops (ofList (entsTree ents)) := by
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_⟩
  · intro f l₁ l₂ h₁ h₂
    obtain ⟨_, m1⟩ := (ha _ _).1 h₁
    obtain ⟨_, m2⟩ := (ha _ _).1 h₂
    exact (hp.uniq m1 m2).1
  · intro f l
    simp only [ofList]
    rw [hp.lookup_iff, ha]
  · intro f d n h
    obtain ⟨ps, hm⟩ := (ha _ _).1 h
    obtain ⟨pps, hq, _⟩ := hp.parent _ hm
    obtain ⟨l', hd⟩ := hq
    exact ⟨l', (ha _ _).2 ⟨_, hd⟩⟩
  · intro f g l h₁ h₂
    obtain ⟨p1, m1⟩ := (ha _ _).1 h₁
    obtain ⟨p2, m2⟩ := (ha _ _).1 h₂
    obtain ⟨q1, hq1, he1⟩ := hp.parent _ m1
    obtain ⟨q2, hq2, he2⟩ := hp.parent _ m2
    simp only at he1 he2 hq1 hq2
    have : q1 = q2 := by
      obtain ⟨par, nm⟩ := l
      cases par with
      | root => simp only [PPath] at hq1 hq2; rw [hq1, hq2]
      | inode d =>
        obtain ⟨_, hd1⟩ := hq1
        obtain ⟨_, hd2⟩ := hq2
        exact (hp.uniq hd1 hd2).2
    subst this
    rw [← he2] at he1
    subst he1
    exact hp.uniq_path m1 m2
  · intro f h
    obtain ⟨la, pa, lb, pb, h1, h2, hlt⟩ := hp.reach_lt ha h
    have := (hp.uniq h1 h2).2
    subst this
    omega

/-! ## Alive candidates -/

theorem alive_iff {ops : List Op} {f : Inode} {x : Option Loc} :
    Alive ops f x ↔ ∃ o ∈ ops, o.inode = f ∧ (∀ q ∈ ops, q.inode = f → hb o q = false) ∧ o.effect = x := by
  simp only [Alive, cands, List.mem_map, Cand.dead]
  constructor
  · rintro ⟨c, ⟨o, ho, rfl⟩, hi, hd, ht⟩
    refine ⟨o, ho, hi, fun q hq hqi => ?_, ht⟩
    simp only at hi
    have := List.any_eq_false.1 hd q hq
    simpa [hqi, hi] using this
  · rintro ⟨o, ho, hi, hd, ht⟩
    refine ⟨_, ⟨o, ho, rfl⟩, hi, ?_, ht⟩
    refine List.any_eq_false.2 fun q hq => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, not_and, Bool.not_eq_true]
    intro hqi
    exact hd q hq (hqi.trans hi)

theorem alive_append_untouched {old new : List Op} {f : Inode} (hf : ∀ q ∈ new, q.inode ≠ f)
    {x : Option Loc} : Alive (old ++ new) f x ↔ Alive old f x := by
  rw [alive_iff, alive_iff]
  constructor
  · rintro ⟨o, ho, hi, hd, ht⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact ⟨o, ho, hi, fun q hq => hd q (List.mem_append_left _ hq), ht⟩
    · exact absurd hi (hf o ho)
  · rintro ⟨o, ho, hi, hd, ht⟩
    refine ⟨o, List.mem_append_left _ ho, hi, fun q hq hqi => ?_, ht⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hd q hq hqi
    · exact absurd hqi (hf q hq)

theorem alive_append_touched {old new : List Op} {q : Op} (hq : q ∈ new)
    (hsaw : ∀ o ∈ old, hb o q = true) (huniq : ∀ q' ∈ new, q'.inode = q.inode → q' = q)
    {x : Option Loc} (h : Alive (old ++ new) q.inode x) : x = q.effect := by
  obtain ⟨o, ho, hi, hd, ht⟩ := alive_iff.1 h
  rcases List.mem_append.1 ho with ho | ho
  · have := hd q (List.mem_append_right _ hq) rfl
    rw [hsaw o ho] at this; cases this
  · rw [huniq o ho hi] at ht; exact ht.symm

theorem alive_append_mk {old new : List Op} {q : Op} (hq : q ∈ new)
    (huniq : ∀ q' ∈ new, q'.inode = q.inode → q' = q) (hself : hb q q = false)
    (hold : ∀ o ∈ old, o.inode ≠ q.inode) : Alive (old ++ new) q.inode q.effect := by
  refine alive_iff.2 ⟨q, List.mem_append_right _ hq, rfl, fun q' hq' hi => ?_, rfl⟩
  rcases List.mem_append.1 hq' with hq' | hq'
  · exact absurd hi (hold q' hq')
  · rw [huniq q' hq' hi]; exact hself

/-! ## Support and alive targets -/

theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup := by
  intro l
  induction hlen : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => exact List.nodup_nil
    | cons a as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.2 ⟨?_, ih _ ?_ _ rfl⟩
      · rw [List.mem_eraseDups]; simp
      · have := List.length_filter_le (fun b => !b == a) as
        simp at hlen; omega

theorem mem_support {ops : List Op} {f : Inode} : f ∈ support ops ↔ ∃ o ∈ ops, o.inode = f := by
  simp [support, List.mem_eraseDups]

theorem support_nodup (ops : List Op) : (support ops).Nodup := nodup_eraseDups _

theorem aliveTargets'_any {ops : List Op} {f : Inode} :
    (aliveTargets' ops f).any Option.isSome = true ↔ ∃ l, Alive ops f (some l) := by
  simp only [aliveTargets', List.any_eq_true, List.mem_filterMap, List.mem_filter, alive_iff]
  constructor
  · rintro ⟨x, ⟨o, ⟨ho, hi⟩, hx⟩, hs⟩
    split at hx
    · cases hx
    · next hn =>
      cases hx
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
      refine ⟨l, o, ho, by simpa using hi, fun q hq hqi => ?_, hl⟩
      simp only [List.any_eq_true, List.mem_filter, not_exists, not_and] at hn
      have := hn q ⟨hq, by simpa using hqi⟩
      simpa using this
  · rintro ⟨l, o, ho, hi, hd, ht⟩
    refine ⟨some l, ⟨o, ⟨ho, by simpa using hi⟩, ?_⟩, rfl⟩
    have hn : ¬ (((ops.filter (·.inode == f)).any fun q => hb o q) = true) := by
      simp only [List.any_eq_true, List.mem_filter, not_exists, not_and]
      intro q ⟨hq, hqi⟩
      rw [hd q hq (by simpa using hqi)]; simp
    simp only [hn, ht, Bool.false_eq_true, ↓reduceIte]

end Mochi.Impl.SnapTree
