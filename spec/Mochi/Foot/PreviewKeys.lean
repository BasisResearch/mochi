import Mochi.Foot.PreviewRead
import Mochi.Foot.KeyPrefix

/-! Compact ancestor tree IDs for a new change. Only the new tree expansion
uses the cache. The public object reader still returns complete objects. -/
namespace Mochi.Foot.PreviewKeys
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Foot.LandState

/-- The miss callback is the only branch that needs the old object. -/
@[inline] def lookup {α : Type} (cache : KeyCache) (hit : List Nat → α)
    (miss : Nat → α) (i : Nat) : α :=
  match cache.entries[i]? with
  | some m => hit (m.tree.map (·.id))
  | none => miss i

def ids (cache : KeyCache) (R : Rd) : Nat → List Nat :=
  lookup cache id (fun i => (treeIdsRd R i).getD [])

theorem ids_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    ids cache R = fun i => (treeIdsRd R i).getD [] := by
  funext i
  unfold ids lookup
  cases h : cache.entries[i]? with
  | none => rfl
  | some m =>
    obtain ⟨c,ho,rfl⟩ := hc i m h
    rw [treeIdsRd, ho]
    rfl

def expand (cache : KeyCache) (R : Rd) (a : NSet) (edits : List CEdit) : Array Tree.Op :=
  if edits.isEmpty then #[] else
    (treeExp (sortIds (a.toList.flatMap (ids cache R))) edits).toArray

theorem expand_eq (cache : KeyCache) (R : Rd) (o : CObj) (hc : cache.Valid R) :
    expand cache R (ancOf R.anc o.deps) (atKey o.edits []) = treeOps R o := by
  unfold expand treeOps
  rw [ids_eq cache R hc]
  dsimp only
  by_cases he : atKey o.edits [] = []
  · rw [he]
    rfl
  · rw [ite_eq_right (fun h => he (List.isEmpty_iff.mp h))]
    split
    · rfl
    · next hn =>
      exfalso
      apply he
      apply List.filter_eq_nil_iff.mpr
      intro e h
      have hb := List.any_eq_false.mp (Bool.eq_false_iff.mpr hn) e h
      cases e <;> simp_all [CEdit.key]

theorem written_eq (R : Rd) (o : CObj) :
    (atKey o.edits []).isEmpty = (treeOps R o).isEmpty := by
  simp [treeOps, Array.isEmpty, treeExp_length]
  cases atKey o.edits [] <;> simp

/-- Share the ancestor set, tree expansion and both root reads. The written
keys depend only on the edits, so a line read need not force a root. -/
@[noinline] def result (cache : KeyCache) (R : Rd) (o : CObj) : Rd :=
  let h := objHash (cobjC.enc o)
  let op := fromOpMap (newOpMap o) R.op
  let a := ancOf R.anc o.deps
  let anc := fun x => if o.id == x then some a else R.anc x
  let edits := atKey o.edits []
  let tops := Thunk.mk fun _ => expand cache R a edits
  let own := fun p X => match p with
    | [] => FRC.applyTree tops.get X
    | _ :: _ => FRC.lines (LandState.apply op anc ((atKey o.edits p).map (·.id)) X.asLines)
  let sn := fun p => own p (merge op anc p (fun d => R.snap d p) o.deps)
  let root := Thunk.mk fun _ => sn []
  let use := useSnapshot R o
  let written := (if edits.isEmpty then [] else [[]]) ++ keysOf o
  let headRoot := Thunk.mk fun _ =>
    if use then root.get else if [] ∈ written then own [] (R.head []) else R.head []
  { main := R.main.push o.id
    storeOrder := R.storeOrder.push o.id
    nextId := (FState.idsOf o).foldl max (R.nextId - 1) + 1
    nextChange := max R.nextChange (o.id + 1)
    headIs := headIs R o
    log := R.log ++ [.submit h, .land o.id]
    obj := objAfter R.obj o
    hasObj := fun q => q == h || R.hasObj q
    writers := writersAfterCached R o
    head := fun p => match p with
      | [] => headRoot.get
      | _ :: _ => if use then sn p else if p ∈ written then own p (R.head p) else R.head p
    snap := fun i p => if o.id == i then match p with
      | [] => root.get
      | _ :: _ => sn p
      else R.snap i p
    op := op
    anc := anc
    text := fromTextMap (newTextMap o.texts) R.text }

theorem result_eq (cache : KeyCache) (R : Rd) (o : CObj) (hc : cache.Valid R) :
    result cache R o = PreviewRd.result R o := by
  rw [PreviewRd.result_eq, afterLand_eq_shared]
  simp only [result, afterLandShared, Thunk.get, expand_eq cache R o hc, written_eq R o]
  rfl

/-- Charge one object lookup on the miss branch, even if the object is
absent. This counts only calls for ancestor tree IDs in one expansion. -/
def meteredIds (cache : KeyCache) (R : Rd) : Nat → List Nat × Nat :=
  lookup cache (fun xs => (xs, 0)) (fun i => ((treeIdsRd R i).getD [], 1))

theorem meteredIds_eq (cache : KeyCache) (R : Rd) (is : List Nat) :
    let rows := is.map (meteredIds cache R)
    (rows.flatMap Prod.fst, (rows.map Prod.snd).sum) =
      (is.flatMap (ids cache R), is.countP fun i => cache.entries[i]?.isNone) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    dsimp only at ih ⊢
    rw [Prod.mk.injEq] at ih
    simp only [List.map_cons, List.flatMap_cons, List.sum_cons, ih.1, ih.2, List.countP_cons]
    cases h : cache.entries[i]? <;> simp [meteredIds, ids, lookup, h, Nat.add_comm]

def metered (cache : KeyCache) (R : Rd) (a : NSet) (edits : List CEdit) : Array Tree.Op × Nat :=
  if edits.isEmpty then (#[], 0) else
    let rows := a.toList.map (meteredIds cache R)
    ((treeExp (sortIds (rows.flatMap Prod.fst)) edits).toArray, (rows.map Prod.snd).sum)

theorem metered_eq (cache : KeyCache) (R : Rd) (a : NSet) (edits : List CEdit) :
    metered cache R a edits = (expand cache R a edits,
      if edits.isEmpty then 0 else a.toList.countP fun i => cache.entries[i]?.isNone) := by
  have h := meteredIds_eq cache R a.toList
  dsimp only at h
  rw [Prod.mk.injEq] at h
  unfold metered expand
  split
  · rfl
  · simp only [h.1, h.2]

/-- A complete ancestor cache eliminates those reads. The old snapshot
reader and the cost of sorting and expanding tree IDs are outside this count. -/
theorem zero_misses (cache : KeyCache) (R : Rd) (o : CObj) (hc : cache.Valid R)
    (hits : ∀ i ∈ (ancOf R.anc o.deps).toList, cache.entries[i]?.isSome = true) :
    metered cache R (ancOf R.anc o.deps) (atKey o.edits []) = (treeOps R o, 0) := by
  rw [metered_eq, expand_eq cache R o hc]
  have h : (ancOf R.anc o.deps).toList.countP (fun i => cache.entries[i]?.isNone) = 0 := by
    rw [List.countP_eq_zero]
    intro i hi
    have hit := hits i hi
    cases he : cache.entries[i]? <;> simp [he] at hit ⊢
  rw [h, ite_self]

#print axioms ids_eq
#print axioms expand_eq
#print axioms written_eq
#print axioms meteredIds_eq
#print axioms metered_eq
#print axioms zero_misses
#print axioms result_eq
end Mochi.Foot.PreviewKeys

