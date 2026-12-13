import Mochi.Foot.LandState
import Mochi.Foot.DeltaMaps
import Mochi.Disk.KeyLsm

/-! Functional reads after a successful submit and landing, without the
global state maps. The object membership and durable log are explicit. -/
namespace Mochi.Foot.LandState
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem writers_delta (s : FState) (p : Path) :
    (writersIx s).getD p [] = Mochi.Disk.deltaW (fun i => s.changes[i]?) s.storeOrder.toList p := by
  unfold writersIx
  rw [← Array.foldr_toList]
  change (s.storeOrder.toList.foldr (Mochi.Disk.stepG (fun i => s.changes[i]?)) {}).getD p [] = _
  rw [Mochi.Disk.foldr_getD]
  simp

/-- Append the new writer only at the keys this change writes. -/
def writersAfter (R : Rd) (o : CObj) (p : Path) : List ChangeId :=
  R.writers p ++ List.replicate (((Mochi.Forge.Thin.expandT o).writes.eraseDups).count p) o.id

/-- Materialize only the new write-key set once for all subsequent queries. -/
def writersAfterCached (R : Rd) (o : CObj) : Path → List ChangeId :=
  let written := Std.HashSet.ofList (o.edits.map (·.key))
  fun p => R.writers p ++ if written.contains p then [o.id] else []

theorem writersAfterCached_eq (R : Rd) (o : CObj) :
    writersAfterCached R o = writersAfter R o := by
  have hw : (Mochi.Forge.Thin.expandT o).writes = o.edits.map (·.key) := by
    simp only [Mochi.Forge.Thin.expandT, Change.writes, List.map_map]
    congr 1
    funext ed
    cases ed <;> rfl
  funext p
  simp only [writersAfterCached, writersAfter, hw, Std.HashSet.contains_ofList,
    List.Nodup.count (Mochi.Impl.SnapTree.nodup_eraseDups _), List.mem_eraseDups]
  by_cases hp : p ∈ o.edits.map (·.key) <;> simp [hp]

@[csimp] theorem writersAfter_eq_cached : @writersAfter = @writersAfterCached := by
  funext R o
  exact (writersAfterCached_eq R o).symm

theorem writersAfter_submit_eq {s t : FState} (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    {o : CObj} (hs : s.submit o = some t) (p : Path) :
    writersAfter R o p = (writersIx t).getD p [] := by
  have F := submit_facts hs
  have hf : ∀ i ∈ s.storeOrder.toList, i ≠ o.id := by
    intro i hi he
    subst i
    have hc := (I.ordMem o.id).1 hi
    rw [F.fresh] at hc
    cases hc
  have ho : Mochi.Disk.deltaW (fun i => t.changes[i]?) s.storeOrder.toList p =
      Mochi.Disk.deltaW (fun i => s.changes[i]?) s.storeOrder.toList p := by
    apply Mochi.Impl.Fast.flatMap_congr'
    intro i hi
    unfold Mochi.Disk.wOf
    dsimp only
    rw [F.chg_old (hf i hi)]
  rw [writers_delta, F.storeOrder, Array.toList_push]
  unfold Mochi.Disk.deltaW
  rw [List.flatMap_append]
  change writersAfter R o p =
    Mochi.Disk.deltaW (fun i => t.changes[i]?) s.storeOrder.toList p ++ _
  rw [ho, ← writers_delta]
  unfold writersAfter
  rw [hR.writers]
  congr 1
  simp [Mochi.Disk.wOf, F.chg_new]

/-- Post-landing reads overlay only the new change. The caller supplies
object membership and the log at the new durable prefix. -/
def afterLand (R : Rd) (o : CObj) (has : Cli.Hash → Bool)
    (log : List (Record Cli.Hash)) : Rd :=
  { main := R.main.push o.id
    storeOrder := R.storeOrder.push o.id
    nextId := (FState.idsOf o).foldl max (R.nextId - 1) + 1
    nextChange := max R.nextChange (o.id + 1)
    headIs := headIs R o
    log := log
    obj := objAfter R.obj o
    hasObj := has
    writers := writersAfter R o
    head := head R o
    snap := fun i p => if o.id == i then snapshot R o p else R.snap i p
    op := opsAfter R.op o
    anc := ancAfter R.anc o.id o.deps
    text := textAfter R.text o }

def ownCached (R : Rd) (o : CObj) (op : OpRead) (anc : AncRead) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (treeOps R o) X
  | _ :: _ => .lines (apply op anc ((atKey o.edits p).map (·.id)) X.asLines)

/-- Cache the new ancestor set as data once, before constructing any of the
per-key read closures. The old reads remain the backing for every old entry. -/
@[noinline] def afterLandCached (R : Rd) (o : CObj) (has : Cli.Hash → Bool)
    (log : List (Record Cli.Hash)) : Rd :=
  let op := opsAfter R.op o
  let a := ancOf R.anc o.deps
  let anc := fun x => if o.id == x then some a else R.anc x
  let sn := fun p => ownCached R o op anc p (merge op anc p (fun d => R.snap d p) o.deps)
  let use := useSnapshot R o
  let written := writes R o
  { main := R.main.push o.id
    storeOrder := R.storeOrder.push o.id
    nextId := (FState.idsOf o).foldl max (R.nextId - 1) + 1
    nextChange := max R.nextChange (o.id + 1)
    headIs := headIs R o
    log := log
    obj := objAfter R.obj o
    hasObj := has
    writers := writersAfter R o
    head := fun p => if use then sn p else if p ∈ written then ownCached R o op anc p (R.head p) else R.head p
    snap := fun i p => if o.id == i then sn p else R.snap i p
    op := op
    anc := anc
    text := textAfter R.text o }

theorem afterLandCached_eq (R : Rd) (o : CObj) (has : Cli.Hash → Bool) (log : List (Record Cli.Hash)) :
    afterLandCached R o has log = afterLand R o has log := by
  rfl

@[noinline] def afterLandMapped (R : Rd) (o : CObj) (has : Cli.Hash → Bool)
    (log : List (Record Cli.Hash)) : Rd :=
  let freshOps := newOpMap o
  let freshTexts := newTextMap o.texts
  let op := fromOpMap freshOps R.op
  let a := ancOf R.anc o.deps
  let anc := fun x => if o.id == x then some a else R.anc x
  let sn := fun p => ownCached R o op anc p (merge op anc p (fun d => R.snap d p) o.deps)
  let use := useSnapshot R o
  let written := writes R o
  { main := R.main.push o.id
    storeOrder := R.storeOrder.push o.id
    nextId := (FState.idsOf o).foldl max (R.nextId - 1) + 1
    nextChange := max R.nextChange (o.id + 1)
    headIs := headIs R o
    log := log
    obj := objAfter R.obj o
    hasObj := has
    writers := writersAfter R o
    head := fun p => if use then sn p else if p ∈ written then ownCached R o op anc p (R.head p) else R.head p
    snap := fun i p => if o.id == i then sn p else R.snap i p
    op := op
    anc := anc
    text := fromTextMap freshTexts R.text }

theorem afterLandMapped_eq (R : Rd) (o : CObj) (has : Cli.Hash → Bool) (log : List (Record Cli.Hash)) :
    afterLandMapped R o has log = afterLandCached R o has log := by
  have hop : fromOpMap (newOpMap o) R.op = opsAfter R.op o := funext (newOpMap_eq o R.op)
  have ht : fromTextMap (newTextMap o.texts) R.text = textAfter R.text o := funext (newTextMap_eq o.texts R.text)
  dsimp only [afterLandMapped]
  rw [hop, ht]
  rfl

@[csimp] theorem afterLandCached_eq_mapped : @afterLandCached = @afterLandMapped := by
  funext R o has log
  exact (afterLandMapped_eq R o has log).symm

@[csimp] theorem afterLand_eq_cached : @afterLand = @afterLandCached := by
  funext R o has log
  exact (afterLandCached_eq R o has log).symm


/-- The functional overlay agrees with the real submit-and-land result at
all reads, including unchanged snapshots and writers in their original order. -/
theorem afterLand_agrees {ob lb : ByteArray} {s t u : FState}
    (hl : FState.loadB ob lb = .ok s) (I : s.Inv)
    {R : Rd} (hR : R.Agrees s) (objs : FObjs) {o : CObj}
    (hs : ({ s with objs } : FState).submit o = some t)
    (hland : t.land o.id = some u) (has : Cli.Hash → Bool)
    (hh : ∀ h, has h = (objs.objs.lookup h).isSome) (log : List (Record Cli.Hash)) :
    (afterLand R o has log).Agrees ({ u with log } : FState) := by
  have F := submit_facts hs
  obtain ⟨o', hc, _, hd, rfl⟩ := FState.land_facts hland
  have he : o' = o := by
    rw [F.chg_new] at hc
    exact (Option.some.inj hc).symm
  subst o'
  have hdm : ∀ d ∈ o.deps, d ∈ s.main.toList := by
    intro d hd'
    have hm := hd d hd'
    rw [F.mainSet] at hm
    exact (I.mainSet d).1 hm
  let R' : Rd := { R with hasObj := fun h => (objs.objs.lookup h).isSome }
  have hR' : R'.Agrees ({ s with objs } : FState) :=
    { hR with hasObj := fun _ => rfl }
  refine {
    main := ?_, storeOrder := ?_, nextId := ?_, nextChange := ?_,
    headIs := headIs_submit_objs_eq hR objs hs, log := rfl,
    obj := ?_, hasObj := ?_, writers := ?_,
    head := head_submit_objs_eq hl hR objs hs hdm,
    snap := ?_, op := opsAfter_submit_eq hs R.op hR.op,
    anc := ancAfter_submit_eq hs R.anc hR.anc,
    text := textAfter_submit_eq hs R.text hR.text }
  · change R.main.push o.id = t.main.push o.id
    rw [hR.main, F.main]
  · change R.storeOrder.push o.id = t.storeOrder
    rw [F.storeOrder, hR.storeOrder]
  · change (FState.idsOf o).foldl max (R.nextId - 1) + 1 = t.nextId
    rw [F.nextId, hR.nextId]
  · change max R.nextChange (o.id + 1) = t.nextChange
    rw [F.nextChange, hR.nextChange]
  · exact objAfter_submit_eq hs R.obj hR.obj
  · intro h
    change has h = (t.objs.objs.lookup h).isSome
    rw [FState.submit_objs_eq hs]
    exact hh h
  · intro p
    exact writersAfter_submit_eq (I.with_ol objs s.log) hR' hs p
  · intro i hi p
    change (if o.id == i then snapshot R o p else R.snap i p) =
      ((t.snaps.insert o.id (t.landMap o.id o.deps)).getD i {}).get p
    rw [FState.snapAt_insert]
    by_cases he : o.id = i
    · subst i
      simp only [beq_self_eq_true, ite_true]
      exact snapshot_submit_objs_eq hl hR objs hs hdm p
    · simp only [beq_iff_eq, he, ite_false]
      have him : i ∈ s.main.toList := by
        change i ∈ (t.main.push o.id).toList at hi
        rw [Array.toList_push, F.main] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact hi
        · exact False.elim (he (List.mem_singleton.1 hi).symm)
      change R.snap i p = t.snapAt i p
      unfold FState.snapAt
      rw [F.snaps]
      exact hR.snap i him p

end Mochi.Foot.LandState
