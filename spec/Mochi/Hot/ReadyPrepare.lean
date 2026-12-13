import Mochi.Hot.Presence
import Mochi.Hot.FileCacheMemo

namespace Mochi.Impl.Agent.ReadyPrepare
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def headPaths (v : FView) : List (List String) :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t => ((liveFiles tops t).filter fun x => !x.2.contains ".mochi").map Prod.snd

theorem skeleton_success (v : FView) {W : WorkspaceB} (hs : Presence.skeleton v = some W) :
    W.map Prod.fst = (headPaths v).mergeSort (fun a b => pathStr a ≤ pathStr b) := by
  unfold Presence.skeleton at hs
  dsimp only at hs
  cases ht : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => simp [ht] at hs
  | some t =>
    simp only [ht] at hs
    let fs := (liveFiles (v.get treePath).treeOps.toList t).filter fun x => !x.2.contains ".mochi"
    let g := fun x : Tree.Inode × List String => if Presence.file v x.1 then some (x.2, ByteArray.empty) else none
    cases hm : fs.mapM g with
    | none => change (fs.mapM g).map mkWorkspaceB = some W at hs; rw [hm] at hs; cases hs
    | some out =>
      change (fs.mapM g).map mkWorkspaceB = some W at hs
      rw [hm] at hs
      cases hs
      have he : fs.map (fun x => (x.2, ByteArray.empty)) = out :=
        mapM_some_map g (fun x => (x.2, ByteArray.empty))
          (fun x b hb => by unfold g at hb; split at hb; exact Option.some.inj hb; cases hb) fs out hm
      rw [Presence.sort_paths, ← he]
      simp only [List.map_map, Function.comp_def]
      simp only [headPaths, ht]
      rfl

theorem head_subset (v : FView) (p : List String)
    (hp : p ∈ ((viewFilesB v).getD []).map Prod.fst) : p ∈ headPaths v := by
  have he := Presence.skeleton_paths v
  cases hs : Presence.skeleton v with
  | none =>
    cases hv : viewFilesB v <;> simp_all
  | some W =>
    cases hv : viewFilesB v with
    | none => simp [hv] at hp
    | some V =>
      simp only [hs, hv, Option.map_some, Option.some.injEq] at he
      simp only [hv, Option.getD_some] at hp
      rw [← he, skeleton_success v hs] at hp
      simpa only [List.mem_mergeSort] using hp

theorem dedup_append {α} [BEq α] [LawfulBEq α] (xs ys : List α)
    (h : ∀ y ∈ ys, y ∈ xs) : (xs ++ ys).eraseDups = xs.eraseDups := by
  rw [List.eraseDups_append]
  have hn : ys.removeAll xs = [] := by
    unfold List.removeAll
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    simp [h y hy]
  simp [hn]

def isTyped (p : List String) : Bool := (typedKind p).isSome || isBoard p

def typedPaths (v : FView) (files : WorkspaceB) : List (List String) :=
  let ws := (files.map Prod.fst).filter isTyped
  let present := Std.HashSet.ofList ws
  if ((headPaths v).filter isTyped).all present.contains then ws.eraseDups
  else Presence.typedPaths v files

theorem typedPaths_eq (v : FView) (files : WorkspaceB) : typedPaths v files = typedPathsB v files := by
  unfold typedPaths
  dsimp only
  split
  · next h =>
    unfold typedPathsB
    rw [List.filter_append]
    symm
    apply dedup_append
    intro p hp
    have hm := List.mem_filter.1 hp
    have hh : p ∈ (headPaths v).filter isTyped :=
      List.mem_filter.2 ⟨head_subset v p hm.1, hm.2⟩
    have hm := List.all_eq_true.1 h p hh
    have hmem : p ∈ (files.map Prod.fst).filter isTyped := by
      simpa only [Std.HashSet.contains_ofList, List.contains_iff_mem] using hm
    exact hmem
  · exact Presence.typedPaths_eq v files

/-- Reuse the head directory index already held by the field reader. -/
def typedPathsC (v : FView) (files : WorkspaceB) (hc : FileCache) : List (List String) :=
  let ws := (files.map Prod.fst).filter isTyped
  let present := Std.HashSet.ofList ws
  let paths := (hc.paths.get.filter fun x => !x.2.contains ".mochi").map Prod.snd
  if (paths.filter isTyped).all present.contains then ws.eraseDups
  else Presence.typedPaths v files

theorem typedPathsC_eq (v : FView) (files : WorkspaceB) :
    typedPathsC v files (fileCache v) = typedPathsB v files := by
  rw [← typedPaths_eq v files]
  unfold typedPathsC typedPaths
  have hp : (((fileCache v).paths.get).filter fun x => !x.2.contains ".mochi").map Prod.snd = headPaths v := by
    unfold fileCache headPaths
    dsimp only [Thunk.get]
    cases ht : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ <;> simp [ht]
  rw [hp]

def fieldStatus (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  let bv := match on with | some n => st.changeView n | none => st.headView
  let hv := st.headView
  let bc := FileCacheMemo.cache bv
  let hc := FileCacheMemo.cache hv
  -- the board only when both sides changed it: what could conflict (and it is large)
  let both := fun (p : List String) =>
    let bb := cacheBytes bc p
    (files.lookup p).map ByteArray.toList != bb && cacheBytes hc p != bb
  let ps := (typedPathsC hv files hc).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match cacheFields bc p, cacheFields hc p,
        (match (files.lookup p).map ByteArray.toList with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (cacheBytes bc p)) (txt (cacheBytes hc p)) (txt ((files.lookup p).map ByteArray.toList))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)

theorem fieldStatus_eq (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
    fieldStatus st on files = fieldStatusB st on files := by
  rw [fieldStatusB_eq_M]
  unfold fieldStatus fieldStatusBM
  simp only [FileCacheMemo.cache_eq, typedPathsC_eq]
  rfl


@[csimp] theorem fieldStatus_eq_ready : @Presence.fieldStatus = @fieldStatus := by
  funext st on files
  rw [fieldStatus_eq, Presence.fieldStatus_eq]

#print axioms typedPaths_eq
#print axioms fieldStatus_eq
end Mochi.Impl.Agent.ReadyPrepare
