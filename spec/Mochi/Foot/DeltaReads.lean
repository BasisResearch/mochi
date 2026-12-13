import Mochi.Foot.LandAfter

namespace Mochi.Foot.LandState
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Build the new change's finite data before closing over per-key reads.
The root snapshots are values, so querying many file keys cannot rebuild them. -/
@[noinline] def afterLandShared (R : Rd) (o : CObj) (has : Cli.Hash → Bool)
    (log : List (Record Cli.Hash)) : Rd :=
  let freshOps := newOpMap o
  let freshTexts := newTextMap o.texts
  let op := fromOpMap freshOps R.op
  let a := ancOf R.anc o.deps
  let anc := fun x => if o.id == x then some a else R.anc x
  let tops := treeOps R o
  let own := fun p X => match p with
    | [] => FRC.applyTree tops X
    | _ :: _ => FRC.lines (apply op anc ((atKey o.edits p).map (·.id)) X.asLines)
  let sn := fun p => own p (merge op anc p (fun d => R.snap d p) o.deps)
  let root := sn []
  let use := useSnapshot R o
  let written := (if tops.isEmpty then [] else [[]]) ++ keysOf o
  let headRoot := if use then root else if [] ∈ written then own [] (R.head []) else R.head []
  let writeSet := Std.HashSet.ofList (o.edits.map (·.key))
  { main := R.main.push o.id
    storeOrder := R.storeOrder.push o.id
    nextId := (FState.idsOf o).foldl max (R.nextId - 1) + 1
    nextChange := max R.nextChange (o.id + 1)
    headIs := headIs R o
    log := log
    obj := objAfter R.obj o
    hasObj := has
    writers := fun p => R.writers p ++ if writeSet.contains p then [o.id] else []
    head := fun p => match p with
      | [] => headRoot
      | _ :: _ => if use then sn p else if p ∈ written then own p (R.head p) else R.head p
    snap := fun i p => if o.id == i then match p with
      | [] => root
      | _ :: _ => sn p
      else R.snap i p
    op := op
    anc := anc
    text := fromTextMap freshTexts R.text }

theorem afterLandShared_eq (R : Rd) (o : CObj) (has : Cli.Hash → Bool) (log : List (Record Cli.Hash)) :
    afterLandShared R o has log = afterLandMapped R o has log := by
  have hw := writersAfterCached_eq R o
  dsimp only [writersAfterCached] at hw
  dsimp only [afterLandShared, afterLandMapped]
  rw [hw]
  congr 1
  · funext p
    cases p <;> rfl
  · funext i p
    cases p <;> rfl

@[csimp] theorem afterLandMapped_eq_shared : @afterLandMapped = @afterLandShared := by
  funext R o has log
  exact (afterLandShared_eq R o has log).symm

@[csimp] theorem afterLand_eq_shared : @afterLand = @afterLandShared := by
  funext R o has log
  exact ((afterLandShared_eq R o has log).trans
    ((afterLandMapped_eq R o has log).trans (afterLandCached_eq R o has log))).symm

end Mochi.Foot.LandState
