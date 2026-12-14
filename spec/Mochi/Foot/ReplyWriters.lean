import Mochi.Foot.ReplyScan
import Mochi.Impl.Agent.TopWriters
import Mochi.Hot.BootIx

/-! Ordered per-key writers for the reply's spans and conflict sides. -/
namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def writerChanges (R2 : Rd) (p : Path) : List (Change Mochi.Impl.R) :=
  (R2.writers p).filterMap fun i => (R2.obj i).map Mochi.Forge.Thin.expandT

theorem writers_objects (st : FState) (p : Path) :
    ((writersIx st).getD p []).filterMap (fun i => st.changes[i]?.map Mochi.Forge.Thin.expandT) =
      (Mochi.Forge.Thin.storeOfT st).filter (fun c => decide (p ∈ c.writes)) := by
  unfold Mochi.Forge.Thin.storeOfT
  rw [writersIx_getD, List.filterMap_filter, List.filter_filterMap]
  congr 1
  funext i
  unfold wr
  cases ho : st.changes[i]? with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Option.getD_some]
    by_cases hp : p ∈ (Mochi.Forge.Thin.expandT o).writes <;> simp [hp, Option.filter]

theorem writerChanges_eq {R2 : Rd} {st : FState} (h : R2.Agrees st) (p : Path) :
    writerChanges R2 p = (store R2).filter (fun c => decide (p ∈ c.writes)) := by
  unfold writerChanges
  simp only [h.writers, h.obj, store_eq h]
  exact writers_objects st p

def spanTabW (R2 : Rd) (v : View) (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => []
  | some t =>
    (liveFiles v.tree t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep (((writerChanges R2 (fileKey f)).filter
        (fun d => d.id == c.id || P d.id)).flatMap fun d => lopsIn (groupEdits d.edits) (fileKey f)))

theorem spanTabW_eq {R2 : Rd} {st : FState} (h : R2.Agrees st)
    (v : View) (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    spanTabW R2 v c P = spanTab v (store R2) c P := by
  unfold spanTabW spanTab
  simp only [writerChanges_eq h, List.filter_filter, span_past]
  rfl

def sidesW (R2 : Rd) (f : Nat) : List (ChangeId × Bytes) :=
  let ws := ((writerChanges R2 (fileKey f)).filter fun c => decide (c.id ∈ R2.main.toList)).map (·.id)
  let es := edges R2
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB es j i
  top.filterMap fun i => ((view R2 (some i)).lines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sidesW_eq {R2 : Rd} {st : FState} (h : R2.Agrees st) (f : Nat) :
    sidesW R2 f = sidesScan R2 f := by
  unfold sidesW sidesScan
  simp only [writerChanges_eq h, idsWhere_eq, List.filter_filter]


/-- Writer pasts are cached as data once, rather than searched for each pair. -/
def sidesCached (R : Rd) (f : Nat) : List (ChangeId × Bytes) :=
  let ws := ((writerChanges R (fileKey f)).filter fun c => decide (c.id ∈ R.main.toList)).map (·.id)
  let es := edges R
  let top := topWritersF es (R.storeOrder.size + 1) ws
  top.filterMap fun i => ((view R (some i)).lines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sidesCached_eq (R : Rd) (f : Nat) : sidesCached R f = sidesW R f := by
  simp only [sidesCached, sidesW, topWritersF_eq]

@[csimp] theorem sidesW_eq_cached : @sidesW = @sidesCached := by
  funext R f
  exact (sidesCached_eq R f).symm

/-- The whole-store part of a side read, as data. `reportHunks` asks for sides
once per conflicted key and each call rebuilt the dep-edge list (`edges`, a
whole-store decode) and the main id list, then built a `View` per side whose
tree field is eager and costs a tree snapshot. Lean eta-expands a definition
whose body is a lambda, so this has to travel as a parameter rather than a `let`
above the inode argument (`decodedCache`/`decodedReader` do the same). -/
structure SidesData where
  edges : List (ChangeId × ChangeId)
  mainIds : List ChangeId
  fuel : Nat

@[noinline] def sidesData (R : Rd) : SidesData :=
  ⟨edges R, R.main.toList, R.storeOrder.size + 1⟩

@[noinline] def sidesOf (sd : SidesData) (R : Rd) (f : Nat) : List (ChangeId × Bytes) :=
  let ws := ((writerChanges R (fileKey f)).filter fun c => decide (c.id ∈ sd.mainIds)).map (·.id)
  let top := topWritersF sd.edges sd.fuel ws
  top.filterMap fun i => ((view R (some i)).lines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sidesOf_eq (R : Rd) : sidesOf (sidesData R) R = sidesCached R := by
  funext f
  simp only [sidesOf, sidesData, sidesCached]
  rfl

def reportHunksW (R : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := view R (some c.id)
  let confPaths := (r.conflicts.filterMap (keyPath src)).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap (keyPath src)).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← fileAt wv p
    let b ← fileAt (view R none) p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, keyPath src k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sidesW R f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => fileAt wv p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

/-- Reuse each view's lazy path/content index across the loop. -/
def reportHunksWM (R : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := view R (some c.id)
  let wc := lazyCache (Thunk.mk fun _ => wv)
  let hc := lazyCache (Thunk.mk fun _ => view R none)
  let confPaths := (r.conflicts.filterMap (keyPath src)).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap (keyPath src)).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← wc.lookup p
    let b ← hc.lookup p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, keyPath src k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sidesW R f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => wc.lookup p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

/-- `reportHunksWM` with the whole-store side data bound once for the whole
report instead of rebuilt for each conflicted key. Thunked, so a report with no
conflicted file still pays nothing. -/
def reportHunksShared (R : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := view R (some c.id)
  let wc := lazyCache (Thunk.mk fun _ => wv)
  let hc := lazyCache (Thunk.mk fun _ => view R none)
  let sdd := Thunk.mk fun _ => sidesData R
  let confPaths := (r.conflicts.filterMap (keyPath src)).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap (keyPath src)).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← wc.lookup p
    let b ← hc.lookup p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, keyPath src k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sidesOf sdd.get R f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => wc.lookup p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

@[csimp] theorem reportHunksWM_eq_shared : @reportHunksWM = @reportHunksShared := by
  funext R src c r
  simp only [reportHunksWM, reportHunksShared, Thunk.get, sidesOf_eq, sidesW_eq_cached]

@[csimp] theorem reportHunksW_eq_M : @reportHunksW = @reportHunksWM := by
  funext R src c r
  unfold reportHunksWM
  simp only [lazyCache_lookup, Thunk.get] <;> rfl





theorem reportHunksW_eq {R2 : Rd} {st : FState} (h : R2.Agrees st)
    (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    reportHunksW R2 src c r = reportHunksScan R2 src c r := by
  unfold reportHunksW reportHunksScan
  simp only [sidesW_eq h]
  rfl

theorem reportHunksW_src_eq {R2 : Rd} {st : FState} (h : R2.Agrees st) (I : st.Inv)
    (c : Change Mochi.Impl.R) (r : Report) :
    reportHunksW R2 (srcWith st []) c r =
      Agent.reportHunks st (srcWith st (Mochi.Forge.Thin.storeOfT st)) c r := by
  rw [reportHunksW_eq h]
  exact reportHunksScan_src_eq h I c r

end Mochi.Foot.ReplyRd
#print axioms Mochi.Foot.ReplyRd.sidesOf_eq
#print axioms Mochi.Foot.ReplyRd.reportHunksWM_eq_shared
