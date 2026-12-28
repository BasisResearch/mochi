import Mochi.Impl.Fast.TreeFast
import Mochi.Remote.TreeOpEq

/-! Certified memoization of per-inode placement. Cache hits require exact
operation-list equality, including pasts, with pointer equality as a shortcut.
No causal, unique-id, append-only or well-formed-tree premise is needed. -/
namespace Mochi.Impl.TreeK
open Mochi.Tree

def groupPlace (gr : List Op) : Option (Option Loc) :=
  -- `aliveTargetsOf`, not a second copy of its body: this file used to repeat the
  -- `gr.any (hb o ·)` scan, so the memo cache paid it too. One implementation, and
  -- `groupPlace_eq` stays an `rfl` because `placeOfF` calls the same thing.
  let xs := aliveTargetsOf gr
  let ls := (xs.filterMap id).eraseDups
  if xs.contains none && !ls.isEmpty then none
  else match ls with
    | [] => some none
    | [l] => some (some l)
    | _ => none

theorem groupPlace_eq (G : Std.HashMap Inode (List Op)) (f : Inode) :
    groupPlace (G.getD f []) = placeOfF G f := rfl

structure PlaceEntry where
  ops : List Op
  result : Option (Option Loc)
  correct : result = groupPlace ops

abbrev PlaceCache := Std.HashMap Inode PlaceEntry

def sameGroup (a b : List Op) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (fun h => decide_eq_true h)

theorem sameGroup_true (a b : List Op) : sameGroup a b = true ↔ a = b := by
  simp [sameGroup, withPtrEq]

def cachedGroup (gr : List Op) (old : Option PlaceEntry) :
    {r : Option (Option Loc) // r = groupPlace gr} :=
  match old with
  | none => ⟨groupPlace gr, rfl⟩
  | some e => if h : sameGroup gr e.ops then
      ⟨e.result, e.correct.trans (congrArg groupPlace ((sameGroup_true ..).1 h).symm)⟩
    else ⟨groupPlace gr, rfl⟩

def placesCacheGo (G : Std.HashMap Inode (List Op)) (old : PlaceCache) :
    List Inode → Option (List (Inode × Loc)) × PlaceCache
  | [] => (some [], {})
  | f :: fs =>
    let (rest, next) := placesCacheGo G old fs
    let gr := G.getD f []
    let r := cachedGroup gr old[f]?
    (rest.bind (fun t => r.val.map fun x => match x with
      | none => t
      | some l => (f, l) :: t), next.insert f ⟨gr, r.val, r.property⟩)

theorem placesCacheGo_eq (G : Std.HashMap Inode (List Op)) (old : PlaceCache)
    (fs : List Inode) :
    (placesCacheGo G old fs).1 = fs.foldr (fun f acc => acc.bind fun t =>
      (placeOfF G f).map fun x => match x with
        | none => t
        | some l => (f, l) :: t) (some []) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [placesCacheGo, List.foldr_cons, ih, (cachedGroup _ _).property, groupPlace_eq]

def flattenCached (s : TSnap) (old : PlaceCache) :
    Option (List (Inode × Loc)) × PlaceCache :=
  let (t, next) := placesCacheGo (groups s.ops) old (dedupN ∅ (s.ops.map Op.inode))
  (t.bind (fun t => if rootedAllF t && distinctF t then some t else none), next)

theorem flattenCached_eq (s : TSnap) (old : PlaceCache) :
    (flattenCached s old).1 = flatten s := by
  rw [flatten_eq_flattenF]
  simp only [flattenCached, placesCacheGo_eq, flattenF, placesOfF]
  rfl

end Mochi.Impl.TreeK
