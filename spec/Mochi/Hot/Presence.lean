import Mochi.Hot.LandHB

/-! Presence and paths do not read the text of every line. These checks retain
all conflict/missing-text failure cases without constructing checkout contents. -/
namespace Mochi.Impl.Agent.Presence
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

 theorem mapM_isSome {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome = xs.all (fun x => (f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, List.all_cons]
    cases f x <;> cases h : xs.mapM f <;> simp_all

/-- Check graph validity and text membership; do not turn any bytes into lists. -/
def file (v : FView) (f : Tree.Inode) : Bool :=
  (FL.flatten v.env (v.get (fileKey f)).asLines).any fun ids => ids.all v.texts.contains

theorem file_eq (v : FView) (f : Tree.Inode) : file v f = (v.fileLines f).isSome := by
  unfold file FView.fileLines
  cases FL.flatten v.env (v.get (fileKey f)).asLines with
  | none => rfl
  | some ids =>
    simp only [Option.any_some, Option.bind_eq_bind, Option.bind_some, mapM_isSome]
    congr 1
    funext x
    cases h : v.texts[x]? <;> simp [Std.HashMap.contains_eq_isSome_getElem?, h]

/-- Same undecided conflicts on the selected immutable base. -/
def undecided (st : FState) (on : Option ChangeId) (named : List String) : List (Nat × List String) :=
  match on with
  | none => []
  | some n =>
    let v := st.changeView n
    let tops := (v.get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    (fs.filter fun (f, _) => !file v f && !named.contains s!"F{f}") ++
    ((treeConflicts tops).eraseDups.filter fun f => !named.contains s!"F{f}").map fun f =>
      (f, (lastPath tops (tops.length + 1) f).getD [])

theorem undecided_eq (st : FState) (on : Option ChangeId) (named : List String) :
    undecided st on named = Agent.undecided st on named := by
  unfold undecided Agent.undecided
  cases on <;> simp only [file_eq, Option.not_isSome]

/-- Only the paths and whether the complete checkout would succeed. -/
def skeleton (v : FView) : Option WorkspaceB :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Tree.Inode × List String) =>
      if file v x.1 then some (x.2, ByteArray.empty) else none).map mkWorkspaceB

theorem sort_paths (W : WorkspaceB) :
    (mkWorkspaceB W).map Prod.fst = (W.map Prod.fst).mergeSort (fun a b => pathStr a ≤ pathStr b) := by
  exact List.map_mergeSort (f := (Prod.fst : List String × ByteArray → List String)) (l := W) (fun _ _ _ _ => rfl)

 theorem mapM_paths {α β γ : Type} (f g : α → Option β) (h : β → γ)
    (e : ∀ a, (f a).map h = (g a).map h) (xs : List α) :
    (xs.mapM f).map (List.map h) = (xs.mapM g).map (List.map h) := by
  rw [mapM_map_option, mapM_map_option]
  congr 1
  funext x
  exact e x

theorem skeleton_paths (v : FView) :
    (skeleton v).map (List.map Prod.fst) = (viewFilesB v).map (List.map Prod.fst) := by
  unfold skeleton viewFilesB
  dsimp only
  cases TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    rw [Option.map_map, Option.map_map]
    simp only [Function.comp_def, sort_paths]
    let fs := (liveFiles (v.get treePath).treeOps.toList t).filter fun x => !x.2.contains ".mochi"
    have hm := mapM_paths
      (fun x : Tree.Inode × List String => if file v x.1 then some (x.2, ByteArray.empty) else none)
      (fun x : Tree.Inode × List String => (v.fileLines x.1).map fun ls =>
        (x.2, (joinLines (ls.map (·.2))).toByteArray)) Prod.fst
      (fun x => by rw [file_eq]; cases v.fileLines x.1 <;> rfl) fs
    have he := congrArg (Option.map (fun ps => ps.mergeSort (fun a b => pathStr a ≤ pathStr b))) hm
    simpa only [Option.map_map, Function.comp_def] using he

def typedPaths (hv : FView) (files : WorkspaceB) : List (List String) :=
  ((files.map (·.1) ++ ((skeleton hv).getD []).map (·.1)).filter
    fun p => (typedKind p).isSome || isBoard p).eraseDups

theorem typedPaths_eq (hv : FView) (files : WorkspaceB) : typedPaths hv files = typedPathsB hv files := by
  have e := skeleton_paths hv
  have h : ((skeleton hv).getD []).map Prod.fst = ((viewFilesB hv).getD []).map Prod.fst := by
    cases hs : skeleton hv <;> cases ht : viewFilesB hv <;> simp_all
  simp only [typedPaths, typedPathsB, h]

def fieldStatus (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  let bv := match on with | some n => st.changeView n | none => st.headView
  let hv := st.headView
  let bc := fileCache bv
  let hc := fileCache hv
  -- the board only when both sides changed it: what could conflict (and it is large)
  let both := fun (p : List String) =>
    let bb := cacheBytes bc p
    (files.lookup p).map ByteArray.toList != bb && cacheBytes hc p != bb
  let ps := (typedPaths hv files).filter fun p => !isBoard p || both p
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
  simp only [typedPaths_eq]
  rfl

#print axioms undecided_eq
#print axioms typedPaths_eq
#print axioms fieldStatus_eq
end Mochi.Impl.Agent.Presence
