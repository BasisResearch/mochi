import Mochi.Forge.Fast

/-!
# The change list without the store (C27-R)

`Repo.changes` reads the whole store: on the thin source (`Thin.srcOfT`) every change is
expanded, and each row then refolds the `merge heads` changes, filtering every dependency
edge against the list of merge ids, and looks its id up in `main` as a list. On the Cove
import (16,894 changes) that is 16 s and 0.75 GB a request.

`changesF st` reads the compact objects instead (no edit is expanded), builds the merge
edges and the sets of merge ids and of `main` once, and folds only through merges: for a
change that is not a merge, `reachSet` has nothing to walk. `changesF_eq`: it is
`Repo.changes (Thin.srcOfT st)`, so (`Thin.answer_srcOfT`) the forge's answer.

`serveR` is `Fast.serveSt` with these reads: the change list and a path's history from
`changesF`, and the reads that never look at the store (files, a directory, a file's bytes,
every file's bytes) from a source with no store, so no request expands the 16,894 changes to
answer them. `serveR_eq`: it prints what `serveSt` prints, so what `mochi forge` answers.

These rows are what the read index (`.mochi/rix`, board C27-R) keeps per change; the
proofs here are the ones it reuses.
-/

namespace Mochi.Forge.LogF

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo

/-- The key a compact edit writes. -/
def cpath : CEdit → Path
  | .tree _ _ => []
  | .line k ks _ _ => k :: ks

theorem thinEdit_path (e : CEdit) : (Thin.thinEdit e).path = cpath e := by
  cases e <;> rfl

/-- A compact change is a `merge heads` change (`Fold.isMerge`). -/
def cIsMerge (o : CObj) : Bool := o.edits.isEmpty && o.info.intent == "merge heads"

theorem isMerge_expandT (o : CObj) : Fold.isMerge (Thin.expandT o) = cIsMerge o := by
  simp [Fold.isMerge, cIsMerge, Thin.expandT]

/-- The compact changes of a fast state, in store order. -/
def objsOf (st : FState) : List CObj := st.storeOrder.toList.filterMap fun c => st.changes[c]?

theorem storeOfT_objs (st : FState) : Thin.storeOfT st = (objsOf st).map Thin.expandT := by
  simp only [Thin.storeOfT, objsOf, List.map_filterMap]

/-- `Fold.foldDeps` with the merge edges `O` built once and the merge ids as a set: only a
merge has anything to walk. -/
def foldDepsO (O : List (ChangeId × ChangeId)) (Ms : Std.HashSet ChangeId) (ds : List ChangeId) :
    List ChangeId :=
  ((ds.flatMap fun d => d :: (if Ms.contains d then reachSet O d else [])).filter
    fun y => !Ms.contains y).eraseDups

/-- The forge's change list (`Repo.changes`) from a fast state. -/
def changesF (st : FState) : List ChangeInfo :=
  let os := objsOf st
  let Ms := Std.HashSet.ofList ((os.filter cIsMerge).map (·.id))
  let E := os.flatMap fun o => o.deps.map (o.id, ·)
  let O := E.filter fun e => Ms.contains e.1
  let mainS := Std.HashSet.ofList st.main.toList
  (os.filter fun o => !Ms.contains o.id).map fun o =>
    ⟨o.id, foldDepsO O Ms o.deps, (o.edits.map cpath).eraseDups, o.info.agent, o.info.intent,
      mainS.contains o.id⟩

/-! ## Proofs -/

theorem contains_ofList_iff (l : List ChangeId) (x : ChangeId) :
    (Std.HashSet.ofList l).contains x = decide (x ∈ l) := by
  rw [Std.HashSet.contains_ofList]
  exact Bool.eq_iff_iff.2 (by simp)

theorem mergeIds_objs (os : List CObj) :
    Fold.mergeIds (os.map Thin.expandT) = (os.filter cIsMerge).map (·.id) := by
  unfold Fold.mergeIds
  rw [List.filter_map, List.map_map]
  have : (Fold.isMerge ∘ Thin.expandT) = cIsMerge := funext isMerge_expandT
  rw [this]; rfl

theorem depEdges_objs (os : List CObj) :
    Fold.depEdges (os.map Thin.expandT) = os.flatMap fun o => o.deps.map (o.id, ·) := by
  unfold Fold.depEdges
  rw [List.flatMap_map]; rfl

/-- Nothing to walk from a vertex no edge leaves. -/
theorem reachSet_none {es : List (ChangeId × ChangeId)} {a : ChangeId} (h : ∀ e ∈ es, e.1 ≠ a) :
    reachSet es a = [] := by
  unfold reachSet
  have h0 : (es.filterMap fun e => if e.1 = a then some e.2 else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he
    simp [h e he]
  rw [h0]
  cases es.length <;> simp [close, grow]

theorem foldDeps_O (M : List ChangeId) (E : List (ChangeId × ChangeId)) (ds : List ChangeId) :
    Fold.foldDeps M E ds =
      foldDepsO (E.filter fun e => (Std.HashSet.ofList M).contains e.1) (Std.HashSet.ofList M) ds := by
  have hO : Fold.outOf M E = E.filter fun e => (Std.HashSet.ofList M).contains e.1 := by
    unfold Fold.outOf
    congr 1; funext e; rw [contains_ofList_iff]
  have hf : (fun y => decide (y ∉ M)) = fun y => !(Std.HashSet.ofList M).contains y := by
    funext y; rw [contains_ofList_iff]; simp
  have hg : (fun d => d :: reachSet (Fold.outOf M E) d) = fun d => d ::
      (if (Std.HashSet.ofList M).contains d then
        reachSet (E.filter fun e => (Std.HashSet.ofList M).contains e.1) d else []) := by
    funext d
    rw [hO, contains_ofList_iff]
    by_cases hd : d ∈ M
    · simp [hd]
    · simp only [hd, decide_false, Bool.false_eq_true, ite_false]
      congr 1
      apply reachSet_none
      intro e he h
      simp only [List.mem_filter, contains_ofList_iff, decide_eq_true_eq] at he
      exact hd (h ▸ he.2)
  unfold Fold.foldDeps foldDepsO
  rw [hf, hg]

/-- **The change list from the compact objects is the forge's.** -/
theorem changesF_eq (st : FState) : changesF st = changes (Thin.srcOfT st) := by
  have hS : (Thin.srcOfT st).store = (objsOf st).map Thin.expandT := storeOfT_objs st
  have hm : (Thin.srcOfT st).main = st.main.toList := rfl
  unfold changes
  rw [hS, hm, mergeIds_objs, List.filter_map, List.map_map]
  unfold changesF
  simp only
  have hp : (fun c => decide (c.id ∉ (List.filter cIsMerge (objsOf st)).map (·.id))) ∘ Thin.expandT =
      fun o => !(Std.HashSet.ofList ((List.filter cIsMerge (objsOf st)).map (·.id))).contains o.id := by
    funext o; simp only [Function.comp, contains_ofList_iff, Thin.expandT]; by_cases h : o.id ∈ List.map (fun x => x.id) (List.filter cIsMerge (objsOf st)) <;> simp [h]
  rw [hp]
  congr 1
  funext o
  have hw : (o.edits.map cpath) = (Thin.expandT o).writes := by
    simp only [Change.writes, Thin.expandT, List.map_map]
    congr 1; funext e; exact (thinEdit_path e).symm
  simp only [Function.comp, ChangeInfo.folded, ChangeInfo.of, Fold.foldedDeps, mergeIds_objs,
    depEdges_objs, foldDeps_O, hw, contains_ofList_iff]
  rfl

/-! ## Serving -/

open Mochi.Impl.Cli Mochi.Forge.Wire Mochi.Forge.Api

/-- The thin source without its store: what the reads that never look at the store need. -/
def srcH (st : FState) : Src :=
  ⟨[], st.main.toList, fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines,
    (st.head.get treePath).treeOps.toList, fun x => st.texts[x]?.map (·.toList)⟩

/-- A path's history (`Views.history`) from `changesF`. -/
def historyF (st : FState) (p : List String) : List ChangeInfo :=
  let ks := (Views.filesUnder ((files (srcH st)).getD []) p).map fun x => fileKey x.1
  (changesF st).filter fun c => c.landed && c.writes.any fun w => ks.contains w

theorem historyF_eq (st : FState) (p : List String) :
    historyF st p = Views.history (Thin.srcOfT st) p := by
  unfold historyF Views.history
  rw [changesF_eq]; rfl

/-- The queries answered without the store. -/
def storeFree : Query → Bool
  | .files | .tree _ | .raw _ | .raws => true
  | _ => false

theorem answer_srcH (st : FState) (q : Query) (h : storeFree q = true) :
    answer (srcH st) q = answer (Thin.srcOfT st) q := by
  cases q <;> simp [storeFree] at h <;> rfl

/-- What `mochi forge` prints for a loaded state, with the reads above (`serveR_eq`). -/
def serveR (q : Query) (st : FState) : List Cli.Action :=
  match q with
  | .changes => [say (encode (.changes (changesF st)) ++ "\n")]
  | .history p => [say (encode (.history p (historyF st (Views.pathParts p))) ++ "\n")]
  | q => if storeFree q then [say (encode (answer (srcH st) q) ++ "\n")] else Fast.serveSt q st

/-- **`serveR` prints what `Fast.serveSt` prints**, so (`Fast.serveSt_eq`) the forge's answer. -/
theorem serveR_eq (q : Query) (st : FState) : serveR q st = Fast.serveSt q st := by
  rw [Fast.serveSt_eq, ← Thin.answer_srcOfT]
  cases q with
  | changes => simp only [serveR, answer, changesF_eq]
  | history p => simp only [serveR, answer, historyF_eq]
  | files => simp only [serveR, storeFree, ite_true]; rw [answer_srcH st .files rfl]
  | tree d => simp only [serveR, storeFree, ite_true]; rw [answer_srcH st (.tree d) rfl]
  | raw p => simp only [serveR, storeFree, ite_true]; rw [answer_srcH st (.raw p) rfl]
  | raws => simp only [serveR, storeFree, ite_true]; rw [answer_srcH st .raws rfl]
  | _ => simp only [serveR, storeFree, Bool.false_eq_true, ite_false]; rw [Fast.serveSt_eq, ← Thin.answer_srcOfT]

end Mochi.Forge.LogF
