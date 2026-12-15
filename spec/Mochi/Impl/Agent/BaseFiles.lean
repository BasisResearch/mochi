import Mochi.Impl.Agent.Cli

/-!
# The base's content, as either a loaded store or a checkpoint can supply it

C27-R-clone-ckpt. `workspace new` and `status` read the base change's files out of a loaded
`FState`: `checkoutActs` takes `(st : FState) (v : FView)` and `statusActs` takes `st` and
reads `st.mainSet` and `st.changeView n`. A checkpoint clone holds main's *content* and no
history, so it cannot build either -- `changeView` needs `st.env` and the per-change
snapshots. The shape here is the one posted on the board before anything was built, and it
is **additive**: `fileActs`, `checkoutActs` and `statusActs` keep their exact definitions,
and the three equalities below say the parameterised forms agree with them, so the client
and the daemon run the same code on different sources of the same data.

What a conflicted file costs is explicit: `fileActs` writes **every side** of one
(`sides st f`), which a checkpoint does not carry, so `BaseFiles.sides` is a field rather
than something derived -- an offline client can answer exactly when it has them, and must
fetch or refuse otherwise.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- A base change's content: its live files with their bytes (`none`: conflicted on that
base), a conflicted file's sides, and the paths a checkout reports as conflicted (which
includes a conflicted *tree*, and so is not derivable from `files`). -/
structure BaseFiles where
  files : List (Tree.Inode × List String × Option Bytes)
  sides : Tree.Inode → List (ChangeId × Bytes)
  conflicted : List (List String)
  /-- The `.mochi/modes` the checkout writes for the shell (C27-R-modes): the base carries it
  because a checkout from a checkpoint has no tree ops to compute it from. -/
  modes : Bytes

/-- What a loaded store supplies, which is what `checkoutActs` and `statusActs` read today. -/
def baseFilesOf (st : FState) (v : FView) : BaseFiles :=
  let tops := (v.get treePath).treeOps.toList
  let t := lenientTree tops
  let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  { files := fs.map fun x => (x.1, x.2, (v.fileLines x.1).map fun ls => joinLines (ls.map (·.2)))
    sides := fun f => sides st f
    conflicted := (fs.filter fun (f, _) =>
      (v.fileLines f).isNone || (treeConflicts tops).contains f).map (·.2)
    modes := modesText tops fs }

/-- `fileActs` from the base's content: the file's bytes, or a conflicted file's first side
with every side beside it. The bytes travel in the triple rather than being looked up by
inode, so this needs no "the file is live" hypothesis. -/
def fileActsOn (B : BaseFiles) (dir : String) (x : Tree.Inode × List String × Option Bytes) :
    List Action :=
  let (f, p, ob) := x
  match ob with
  | some b => [mkParent dir p, safeWrite (underDir dir p) b]
  | none =>
    let sd := B.sides f
    [mkParent dir p, safeWrite (underDir dir p) ((sd.head?.map (·.2)).getD [])] ++
      sd.flatMap fun (i, b) =>
        [mkParent dir (".mochi" :: "conflicts" :: p),
         safeWrite (underDir dir (".mochi" :: "conflicts" :: p.dropLast ++ [s!"{p.getLast?.getD ""}.{i}"])) b]

/-- `checkoutActs` from the base's content. -/
def checkoutActsOn (now : Nat) (json : Bool) (ws : String) (B : BaseFiles) (dir : String)
    (marker : Base) : List Action :=
  [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
   safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++
    B.files.flatMap (fileActsOn B dir) ++
    [safeWrite (baseFile dir) marker.render.toUTF8.toList, safeWrite (readsFile dir) [],
     safeWrite (modesFile dir) B.modes] ++
    checkoutOut json ws dir marker B.files.length B.conflicted ++
    [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

/-- The workspace a checkout of this base wrote, which is what `status` compares against
(`Agent.viewFilesAny`'s shape: a conflicted file as its first side). -/
def baseWorkspace (B : BaseFiles) : List (List String × Bytes) :=
  mkWorkspace (B.files.map fun x => (x.2.1, x.2.2.getD (((B.sides x.1).head?.map (·.2)).getD [])))

/-- `status` from the base's content: whether the base landed, and the base's files. -/
def statusActsOn (json : Bool) (ws : String) (inp : Input) (landed : ChangeId → Bool)
    (B : ChangeId → BaseFiles) : List Action :=
  let dir := wsDir ws
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !landed n then failA json s!"change {n} has not landed" else
    let W := baseWorkspace (B n)
    let conf := ((B n).files.filter fun x => x.2.2.isNone).map (·.2.1)
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    let (chg, add, rem) := wsDiff mine W
    let clean := chg.isEmpty && add.isEmpty && rem.isEmpty && conf.isEmpty
    let ps (l : List (List String)) : J := .arr (l.map fun p => .str (pathStr p))
    let confLines := conf.map fun p =>
      say s!"  conflicted on main: {pathStr p} (this workspace has its first side; the others are in .mochi/conflicts/; a landing that writes it replaces every side)\n"
    (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("base", .num n),
      ("clean", .bool clean), ("changed", ps chg), ("added", ps add), ("removed", ps rem),
      ("base_conflicted", ps conf), ("exit", .num exitOk)])]
    else if clean then [say s!"{wsId ws}: no edits on change {n} (all of it is on main)\n"]
    else [say s!"{wsId ws}: on change {n}, {chg.length} changed, {add.length} added, {rem.length} removed\n"] ++
      (chg.map fun p => say s!"  M {pathStr p}\n") ++ (add.map fun p => say s!"  A {pathStr p}\n") ++
      (rem.map fun p => say s!"  D {pathStr p}\n") ++ confLines) ++ [.exit exitOk]

/-! ## The three equalities: the parameterised forms are the commands

Each is stated as it was posted on the board before any of this was built, except that
`fileActsOn` takes the file's bytes in its triple, so it needs no "this file is live"
premise.
-/

theorem flatMap_pointwise {α β : Type} (f g : α → List β) (h : ∀ x, f x = g x) :
    ∀ l : List α, l.flatMap f = l.flatMap g
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, List.flatMap_cons, h x, flatMap_pointwise f g h l]

/-- `mapM` only succeeds where every element does. -/
theorem mapM_isSome {α β : Type} (g : α → Option β) : ∀ (l : List α) (W : List β),
    l.mapM g = some W → ∀ x ∈ l, (g x).isSome = true
  | [], _, _, _, hx => by cases hx
  | a :: l, W, h, x, hx => by
    rw [List.mapM_cons] at h
    cases hg : g a with
    | none => rw [hg] at h; simp at h
    | some b =>
      cases hm : l.mapM g with
      | none => rw [hg, hm] at h; simp at h
      | some W' =>
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hg]; rfl
        · exact mapM_isSome g l W' hm x hx

/-- **One file's checkout actions are the store's.** Stated of any `BaseFiles` whose sides
are the store's, so nothing here has to unfold `baseFilesOf`. -/
theorem fileActsOn_eq (B : BaseFiles) (st : FState) (v : FView) (dir : String)
    (hs : ∀ f, B.sides f = sides st f) (f : Tree.Inode) (p : List String) :
    fileActsOn B dir (f, p, (v.fileLines f).map fun ls => joinLines (ls.map (·.2)))
      = fileActs st v dir (f, p) := by
  cases h : v.fileLines f <;> simp [fileActsOn, fileActs, h, hs]

/-- The per-file actions of a whole checkout, with the triples built from the view. -/
theorem flatMap_triples (B : BaseFiles) (st : FState) (v : FView) (dir : String)
    (hs : ∀ f, B.sides f = sides st f) : ∀ fs : List (Tree.Inode × List String),
    (fs.map fun x => (x.1, x.2, (v.fileLines x.1).map fun ls => joinLines (ls.map (·.2)))).flatMap
        (fileActsOn B dir) = fs.flatMap (fileActs st v dir)
  | [] => rfl
  | x :: fs => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons,
      fileActsOn_eq B st v dir hs x.1 x.2, flatMap_triples B st v dir hs fs]

/-- **`workspace new` from the base's content writes what the store writes**, file for file,
side for side, with the same reply and the same event. -/
theorem checkoutActsOn_eq_of (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Base) (B : BaseFiles)
    (hs : ∀ f, B.sides f = sides st f)
    (hf : B.files = ((liveFiles (v.get treePath).treeOps.toList
        (lenientTree (v.get treePath).treeOps.toList)).filter
          fun (_, p) => !p.contains ".mochi").map
            fun x => (x.1, x.2, (v.fileLines x.1).map fun ls => joinLines (ls.map (·.2))))
    (hc : B.conflicted = (((liveFiles (v.get treePath).treeOps.toList
        (lenientTree (v.get treePath).treeOps.toList)).filter
          fun (_, p) => !p.contains ".mochi").filter fun (f, _) =>
            (v.fileLines f).isNone
              || (treeConflicts (v.get treePath).treeOps.toList).contains f).map (·.2))
    (hm : B.modes = modesText (v.get treePath).treeOps.toList
      ((liveFiles (v.get treePath).treeOps.toList
        (lenientTree (v.get treePath).treeOps.toList)).filter
          fun (_, p) => !p.contains ".mochi")) :
    checkoutActsOn now json ws B dir marker = checkoutActs now json ws st v dir marker := by
  unfold checkoutActsOn checkoutActs
  rw [hf, hc, hm, List.length_map, flatMap_triples B st v dir hs]

theorem checkoutActsOn_eq (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (marker : Base) :
    checkoutActsOn now json ws (baseFilesOf st v) dir marker
      = checkoutActs now json ws st v dir marker :=
  checkoutActsOn_eq_of now json ws st v dir marker (baseFilesOf st v)
    (fun _ => rfl) rfl rfl rfl

/-- The workspace a checkout of this base wrote is the one `status` compares against. -/
theorem baseWorkspace_eq (st : FState) (v : FView) :
    baseWorkspace (baseFilesOf st v) = Agent.viewFilesAny st v := by
  unfold baseWorkspace baseFilesOf Agent.viewFilesAny
  refine congrArg mkWorkspace ?_
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases h : v.fileLines x.1 <;> simp [Function.comp_def, h]

/-- The paths it reports as conflicted are the ones `status` reports. -/
theorem baseConf_eq (st : FState) (v : FView) :
    ((baseFilesOf st v).files.filter fun x => x.2.2.isNone).map (·.2.1)
      = ((liveFiles (v.get treePath).treeOps.toList
          (lenientTree (v.get treePath).treeOps.toList)).filter
            fun (x : Tree.Inode × List String) =>
              (v.fileLines x.1).isNone && !x.2.contains ".mochi").map (·.2) := by
  show ((((liveFiles (v.get treePath).treeOps.toList
      (lenientTree (v.get treePath).treeOps.toList)).filter
        fun (_, p) => !p.contains ".mochi").map
          fun x => (x.1, x.2, (v.fileLines x.1).map fun ls => joinLines (ls.map (·.2)))).filter
      fun x => x.2.2.isNone).map (·.2.1) = _
  rw [List.filter_map, List.map_map, List.filter_filter]
  refine congrArg (List.map _) (List.filter_congr fun x _ => ?_)
  simp [Function.comp_def, Bool.and_comm]

/-- Where every file of a list flattens, the checkout's own rendering of it is what `mapM`
produced. Stated with the file list abstract, so nothing unfolds a view. -/
theorem map_of_mapM (st : FState) (v : FView) : ∀ (fs : List (Tree.Inode × List String))
    (W0 : List (List String × Bytes)),
    (fs.mapM fun x => (v.fileLines x.1).map fun ls => (x.2, joinLines (ls.map (·.2)))) = some W0 →
    (fs.map fun x => match v.fileLines x.1 with
      | some ls => (x.2, joinLines (ls.map (·.2)))
      | none => (x.2, ((sides st x.1).head?.map (·.2)).getD [])) = W0 := by
  intro fs W0 hm
  refine mapM_some_map _ _ (fun x bb hx => ?_) fs W0 hm
  cases hl : v.fileLines x.1 with
  | none => rw [hl] at hx; cases hx
  | some ls =>
    rw [hl] at hx
    simp only [Option.map_some, Option.some.injEq] at hx
    simpa using hx

/-- …and then nothing in it is conflicted. -/
theorem conf_nil_of_mapM (v : FView) : ∀ (fs : List (Tree.Inode × List String))
    (W0 : List (List String × Bytes)),
    (fs.mapM fun x => (v.fileLines x.1).map fun ls => (x.2, joinLines (ls.map (·.2)))) = some W0 →
    ((fs.map fun x => (x.1, x.2, (v.fileLines x.1).map fun ls => joinLines (ls.map (·.2)))).filter
      fun x => x.2.2.isNone).map (·.2.1) = [] := by
  intro fs W0 hm
  have hsome := mapM_isSome _ _ _ hm
  refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun x hx => ?_)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hy' := hsome y hy
  simp only [Bool.not_eq_true, Option.isNone_iff_eq_none]
  cases hl : v.fileLines y.1 with
  | none => rw [hl] at hy'; cases hy'
  | some ls => simp [hl]

set_option maxHeartbeats 1000000 in
/-- **Where every file flattens**, the base's content is the workspace `viewFiles` gives and
nothing is conflicted. -/
theorem viewFiles_some (st : FState) (v : FView) (W : List (List String × Bytes))
    (hv : viewFiles v = some W) :
    baseWorkspace (baseFilesOf st v) = W ∧
      ((baseFilesOf st v).files.filter fun x => x.2.2.isNone).map (·.2.1) = [] := by
  revert hv
  unfold viewFiles
  dsimp only
  cases ht : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => intro h; cases h
  | some t =>
    dsimp only
    have hlt : lenientTree (v.get treePath).treeOps.toList = t := lenientTree_clean ht
    cases hm : (((liveFiles (v.get treePath).treeOps.toList t).filter
        fun (_, p) => !p.contains ".mochi").mapM fun x =>
          (v.fileLines x.1).map fun ls => (x.2, joinLines (ls.map (·.2)))) with
    | none => intro h; simp at h
    | some W0 =>
      intro h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hva : Agent.viewFilesAny st v
          = mkWorkspace (((liveFiles (v.get treePath).treeOps.toList
              (lenientTree (v.get treePath).treeOps.toList)).filter
                fun (_, p) => !p.contains ".mochi").map
            fun x => match v.fileLines x.1 with
              | some ls => (x.2, joinLines (ls.map (·.2)))
              | none => (x.2, ((sides st x.1).head?.map (·.2)).getD [])) := rfl
      have hfiles : (baseFilesOf st v).files
          = ((liveFiles (v.get treePath).treeOps.toList t).filter
              fun (_, p) => !p.contains ".mochi").map
              fun x => (x.1, x.2, (v.fileLines x.1).map fun ls => joinLines (ls.map (·.2))) := by
        show (((liveFiles _ (lenientTree _)).filter _).map _) = _
        rw [hlt]
      refine ⟨?_, ?_⟩
      · rw [baseWorkspace_eq, hva, hlt]
        exact congrArg mkWorkspace (map_of_mapM st v _ _ hm)
      · rw [hfiles]
        exact conf_nil_of_mapM v _ _ hm

set_option maxHeartbeats 1000000 in
/-- **`status` from the base's content is `status`.** The conflicted paths it reports are the
files the base holds no lines for, which is what `viewFiles` failing says; a conflicted
*tree* alone leaves every file readable, and then both forms compare against the same
workspace. -/
theorem statusActsOn_eq (json : Bool) (ws : String) (inp : Input) (st : FState) :
    statusActsOn json ws inp (fun n => st.mainSet.contains n)
        (fun n => baseFilesOf st (st.changeView n))
      = statusActs json ws inp st := by
  unfold statusActsOn statusActs
  cases Base.parse inp.base with
  | none => rfl
  | some b =>
    cases b with
    | head _ => rfl
    | change n =>
      dsimp only
      split
      · rfl
      · cases hv : viewFiles (st.changeView n) with
        | none =>
          simp only [hv]
          rw [baseWorkspace_eq, baseConf_eq]
        | some W =>
          obtain ⟨h1, h2⟩ := viewFiles_some st (st.changeView n) W hv
          simp only [hv]
          rw [h1, h2]

end Mochi.Impl.Agent
