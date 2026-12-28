import Mochi.Impl.Agent.Cli
import Mochi.Impl.Fast.SnapshotB
import Mochi.Impl.Fast.SnapshotBA
import Mochi.Impl.ByteArr

/-!
# The landing over byte-array files (C27-S3)

The agent planner reads the workspace as `List UInt8` per file (`Input.files`):
on Cove (1,271 files, 31 MB) that is about 750 MB per copy, and a landing made
three (the decoded request, the snapshot's line split of every kept file, the
base's flattened lines). This file builds the landing's steps over
`WorkspaceB` (files as `ByteArray`), each proved equal to its list version on
the converted workspace (`WorkspaceB.toW`), converting a file to a list only
when it is a Lean file P4 must rewrite, or a new or changed file.

* `p4RebaseB_eq`: P4's rewrite.
* `snapOnB_eq`, `landStoreOnB_eq`, `landWithOnB_eq`: the snapshot and the
  landing's store actions and reply (`doSnapshotB_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `p4StepF` on a file held as a byte array. -/
def p4StepB (base main : FView) (lb0 lm0 : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  let p := x.1
  if !Search.isLeanPath p then (x, []) else
  match linesAtL base lb0 p, linesAtL main lm0 p with
  | some lb, some lm =>
    if lb == lm then (x, []) else
    let bytes := x.2.toList
    let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
    let cs := contested lb lm lw p
    if cs.isEmpty then (x, []) else
    ((p, (joinLines (replaceDecls lw cs)).toByteArray), cs.map fun tc => (p, nameStr tc.1.name))
  | _, _ => (x, [])

def p4RebaseB (base main : FView) (W : WorkspaceB) : WorkspaceB × List (List String × String) :=
  let lb0 := viewLive base
  let lm0 := viewLive main
  let r := W.map (p4StepB base main lb0 lm0)
  (r.map (·.1), r.flatMap (·.2))

theorem p4StepB_eq (base main : FView) (lb0 lm0 : Option (List (Tree.Inode × List String)))
    (x : List String × ByteArray) :
    (fun r => ((r.1.1, r.1.2.toList), r.2)) (p4StepB base main lb0 lm0 x) =
      p4StepF base main lb0 lm0 (x.1, x.2.toList) := by
  obtain ⟨p, b⟩ := x
  unfold p4StepB p4StepF
  dsimp only
  by_cases hp : Search.isLeanPath p = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases linesAtL base lb0 p <;> cases linesAtL main lm0 p <;> simp only []
    rename_i lb lm
    by_cases he : (lb == lm) = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [BA.toList_toByteArray]
  · simp [hp]

/-- **P4 over byte arrays is P4 on the converted workspace.** -/
theorem p4RebaseB_eq (base main : FView) (W : WorkspaceB) :
    ((p4RebaseB base main W).1.toW, (p4RebaseB base main W).2) = p4RebaseF base main W.toW := by
  unfold p4RebaseB p4RebaseF WorkspaceB.toW
  simp only [List.map_map]
  have h := p4StepB_eq base main (viewLive base) (viewLive main)
  have h1 : ∀ x, (fun r : (List String × ByteArray) × List (List String × String) => (r.1.1, r.1.2.toList))
      (p4StepB base main (viewLive base) (viewLive main) x) =
      (p4StepF base main (viewLive base) (viewLive main) (x.1, x.2.toList)).1 := fun x => congrArg (·.1) (h x)
  have h2 : ∀ x, (p4StepB base main (viewLive base) (viewLive main) x).2 =
      (p4StepF base main (viewLive base) (viewLive main) (x.1, x.2.toList)).2 := fun x => congrArg (·.2) (h x)
  simp only [Function.comp_def, h1, h2, List.flatMap_map]

/-! ## The snapshot and the landing's actions -/

/-- `mkWorkspace` on byte arrays. -/
def mkWorkspaceB (files : WorkspaceB) : WorkspaceB := files.mergeSort fun a b => pathStr a.1 ≤ pathStr b.1

theorem mkWorkspaceB_toW (files : WorkspaceB) : (mkWorkspaceB files).toW = mkWorkspace files.toW :=
  List.map_mergeSort fun _ _ _ _ => rfl

/-- `snapOn` on byte arrays. -/
def snapOnB (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotB (mkWorkspaceB files) on ag it rd with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- `snapOnB` for a landing that also sets modes. -/
def snapOnBFolded (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotBFolded (mkWorkspaceB files) on ag it rd ms with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- Nothing to fold is `snapOnB` itself. -/
theorem snapOnBFolded_nil (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) :
    snapOnBFolded st files on ag it rd [] = snapOnB st files on ag it rd := by
  unfold snapOnBFolded snapOnB
  rw [FState.doSnapshotBFolded_nil]

theorem snapOnB_eq (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : snapOnB st files on ag it rd = snapOn st files.toW on ag it rd := by
  unfold snapOnB snapOn
  rw [← mkWorkspaceB_toW, wfB_toW, doSnapshotB_eq]
  rfl

/-- `landStoreOn` on byte arrays. -/
def landStoreOnB (o l : Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := snapOnB st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnB` for a landing that also sets modes. -/
def landStoreOnBFolded (o l : Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnBFolded st files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnB` itself. -/
theorem landStoreOnBFolded_nil (o l : Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnBFolded o l st files _dir ag it rd on cid [] = landStoreOnB o l st files _dir ag it rd on cid := by
  unfold landStoreOnBFolded landStoreOnB
  rw [snapOnBFolded_nil]

theorem landStoreOnB_eq (o l : Bytes) (st : FState) (files : WorkspaceB) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnB o l st files dir ag it rd on cid = landStoreOn o l st files.toW dir ag it rd on cid := by
  unfold landStoreOnB landStoreOn
  rw [snapOnB_eq]
  rfl

/-- The reply reads the workspace's base, facts and policy, not its files. -/
theorem landReplyOf_files (inp : Input) (F : List (List String × Bytes)) (json : Bool) (ws dir : String)
    (cid : ChangeId) (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dr : List (List String × String)) (rf : Bool) (r : Except String (FState × Change R × Report)) :
    landReplyOf { inp with files := F } json ws dir cid extra dr rf r = landReplyOf inp json ws dir cid extra dr rf r := rfl

/-- `landWithOn` on byte arrays. -/
def landWithOnB (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let sa := landStoreOnB o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnB` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnBFolded (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnBFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnB_eq (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) :
    landWithOnB inp json ws o l st dir ag it rd on cid extra pr =
      landWithOn inp json ws o l st dir ag it rd on cid extra (pr.1.toW, pr.2) := by
  unfold landWithOnB landWithOn
  rw [landStoreOnB_eq]
  rfl

/-! ## The landing check -/

/-- Two byte-array workspaces are the same: the same paths and bytes in order. -/
def eqWB : WorkspaceB → WorkspaceB → Bool
  | [], [] => true
  | a :: F, b :: W => a.1 == b.1 && a.2.data == b.2.data && eqWB F W
  | _, _ => false

theorem eqWB_eq : ∀ (F W : WorkspaceB), eqWB F W = (F.toW == W.toW)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: F, b :: W => by
    have hd : (a.2.data == b.2.data) = (a.2.toList == b.2.toList) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, BA.toList_eq_iff]
      exact ⟨fun h => ByteArray.ext h, fun h => h ▸ rfl⟩
    simp only [eqWB, hd, eqWB_eq F W, WorkspaceB.toW, List.map_cons]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq]

theorem mapM_map_option {α β γ : Type} (f : α → Option β) (g : β → γ) : ∀ l : List α,
    (l.mapM f).map (List.map g) = l.mapM (fun x => (f x).map g)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons]
    cases f x with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [← mapM_map_option f g l]
      cases l.mapM f <;> simp

/-- `viewFiles` as byte arrays (each file's lines joined into one array). -/
def viewFilesB (v : FView) : Option WorkspaceB :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Tree.Inode × List String) =>
      (v.fileLines x.1).map fun (ls : List (Nat × Bytes)) => (x.2, (joinLines (ls.map (·.2))).toByteArray)).map
        mkWorkspaceB

theorem viewFilesB_eq (v : FView) : (viewFilesB v).map WorkspaceB.toW = viewFiles v := by
  unfold viewFilesB viewFiles
  dsimp only
  cases TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    rw [Option.map_map]
    have : (WorkspaceB.toW ∘ mkWorkspaceB) = mkWorkspace ∘ WorkspaceB.toW := by
      funext W; exact mkWorkspaceB_toW W
    rw [this, ← Option.map_map]
    congr 1
    unfold WorkspaceB.toW
    rw [mapM_map_option]
    congr 1; funext x
    rw [Option.map_map]
    congr 1; funext ls
    simp [BA.toList_toByteArray]

/-- `p4On` on byte arrays. -/
def p4OnB (st : FState) (files : WorkspaceB) (on : Option ChangeId) : WorkspaceB × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then p4RebaseB (st.changeView b) st.headView files else (files, [])
  | none => (files, [])

theorem p4OnB_eq (st : FState) (files : WorkspaceB) (on : Option ChangeId) :
    ((p4OnB st files on).1.toW, (p4OnB st files on).2) = p4On st files.toW on := by
  unfold p4OnB p4On
  cases on with
  | none => rfl
  | some b =>
    dsimp only
    split
    · rw [p4Rebase_eq_F]; exact p4RebaseB_eq _ _ _
    · rfl

/-- `p4LandedOn` on byte arrays. -/
def p4LandedOnB (st : FState) (s0 : Option FState) (i : ChangeId) (b : Base) (files : WorkspaceB) : Bool :=
  match s0 with
  | some s0 =>
    let pr := p4OnB s0 files (baseOn s0 b).1
    !pr.2.isEmpty && (match viewFilesB (st.changeView i) with
      | some F => eqWB F (mkWorkspaceB pr.1)
      | none => false)
  | none => false

theorem p4LandedOnB_eq (st : FState) (s0 : Option FState) (i : ChangeId) (b : Base) (files : WorkspaceB) :
    p4LandedOnB st s0 i b files = p4LandedOn st s0 i b files.toW := by
  unfold p4LandedOnB p4LandedOn
  cases s0 with
  | none => rfl
  | some s0 =>
    dsimp only
    rw [← p4OnB_eq, ← viewFilesB_eq]
    dsimp only
    rw [← mkWorkspaceB_toW]
    cases viewFilesB (st.changeView i) with
    | none => rfl
    | some F => simp only [Option.map_some, eqWB_eq]; rfl

/-- `p4Shape` on byte arrays. -/
def p4ShapeB (F W : WorkspaceB) : Bool :=
  F.map (·.1) == W.map (·.1) &&
    eqWB (F.filter fun x => !Search.isLeanPath x.1) (W.filter fun x => !Search.isLeanPath x.1)

theorem filter_toW (F : WorkspaceB) : WorkspaceB.toW (F.filter fun x => !Search.isLeanPath x.1) =
    F.toW.filter fun x => !Search.isLeanPath x.1 := by
  unfold WorkspaceB.toW; rw [List.filter_map]; rfl

theorem p4ShapeB_eq (F W : WorkspaceB) : p4ShapeB F W = p4Shape F.toW W.toW := by
  unfold p4ShapeB p4Shape
  rw [eqWB_eq, filter_toW, filter_toW]
  simp only [WorkspaceB.toW, List.map_map]
  rfl

/-- `priorLandingW` on byte arrays: each candidate's snapshot is compared as byte arrays. -/
def priorLandingWB (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : WorkspaceB) : Option ChangeId :=
  let W := mkWorkspaceB files
  st.main.toList.find? fun i => match st.changes[i]? with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b &&
        (match viewFilesB (st.changeView i) with
         | some F => eqWB F W || (p4ShapeB F W && p4LandedOnB st (pre i) i b files)
         | none => false)
    | none => false

theorem priorLandingWB_eq (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : WorkspaceB) : priorLandingWB st pre ag it b files = priorLandingW st pre ag it b files.toW := by
  unfold priorLandingWB priorLandingW
  dsimp only
  congr 1; funext i
  cases st.changes[i]? with
  | none => rfl
  | some c =>
    dsimp only
    congr 1
    rw [← viewFilesB_eq, ← mkWorkspaceB_toW]
    cases viewFilesB (st.changeView i) with
    | none => rfl
    | some F => simp only [Option.map_some, eqWB_eq, p4ShapeB_eq, p4LandedOnB_eq]

/-! ## The checked landing -/

theorem landWithOn_files (inp : Input) (F : List (List String × Bytes)) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOn { inp with files := F } json ws o l st dir ag it rd on cid extra pr =
      landWithOn inp json ws o l st dir ag it rd on cid extra pr := rfl

/-- `landCheckedOn` with the workspace's files as byte arrays (`inp`'s own files unread). -/
def landCheckedOnB (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4OnB st files on
  let acts := landWithOnB inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem p4FilesOn_eq_p4On (st : FState) (files : List (List String × Bytes)) (on : Option ChangeId) :
    p4FilesOn st files on = p4On st files on := rfl

/-- **The checked landing over byte arrays is the checked landing on the converted files.** -/
theorem landCheckedOnB_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnB inp files json ws o l st dir ag it rd b on cid extra =
      landCheckedOn { inp with files := files.toW } json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnB landCheckedOn
  dsimp only
  rw [landWithOnB_eq, p4FilesOn_eq_p4On, ← p4OnB_eq]
  simp only [priorLandingWB_eq]
  rfl

/-! ## The land handler's other readers of the files -/

/-- `builtRoots` on byte arrays: a Lean file is converted to compare it with the base. -/
def builtRootsB (fileAt : List String → Option (List Bytes)) (files : WorkspaceB) : List (List String) :=
  (files.filter fun (p, b) => Search.isLeanPath p && fileAt p != some (splitLines b.toList)).map (·.1)

theorem builtRootsB_eq (fileAt : List String → Option (List Bytes)) (files : WorkspaceB) :
    builtRootsB fileAt files = builtRoots fileAt files.toW := by
  unfold builtRootsB builtRoots WorkspaceB.toW
  rw [List.filter_map, List.map_map]
  rfl

/-- `typedPaths` on byte arrays (the head's files as byte arrays, for their paths). -/
def typedPathsB (hv : FView) (files : WorkspaceB) : List (List String) :=
  ((files.map (·.1) ++ ((viewFilesB hv).getD []).map (·.1)).filter
    fun p => (typedKind p).isSome || isBoard p).eraseDups

theorem paths_toW (F : WorkspaceB) : F.toW.map (·.1) = F.map (·.1) := by
  unfold WorkspaceB.toW; rw [List.map_map]; rfl

theorem typedPathsB_eq (hv : FView) (files : WorkspaceB) : typedPathsB hv files = typedPaths hv files.toW := by
  unfold typedPathsB typedPaths
  rw [← viewFilesB_eq, paths_toW]
  cases viewFilesB hv with
  | none => rfl
  | some F => simp only [Option.map_some, Option.getD_some, paths_toW]

/-- `fieldStatus` on byte arrays: a typed file is converted when it is looked up. -/
def fieldStatusB (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  let bv := match on with | some n => st.changeView n | none => st.headView
  let hv := st.headView
  -- the board only when both sides changed it: what could conflict (and it is large)
  let both := fun (p : List String) =>
    let bb := viewBytes bv p
    (files.lookup p).map ByteArray.toList != bb && viewBytes hv p != bb
  let ps := (typedPathsB hv files).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match viewFields bv p, viewFields hv p,
        (match (files.lookup p).map ByteArray.toList with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (viewBytes bv p)) (txt (viewBytes hv p)) (txt ((files.lookup p).map ByteArray.toList))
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

/-- The same plan with one shared path/content cache per view. -/
def fieldStatusBM (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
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
  let ps := (typedPathsB hv files).filter fun p => !isBoard p || both p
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

@[csimp] theorem fieldStatusB_eq_M : @fieldStatusB = @fieldStatusBM := by
  funext st on files
  unfold fieldStatusBM
  simp only [cacheBytes_eq, cacheFields_eq] <;> rfl


theorem fieldStatusB_eq (st : FState) (on : Option ChangeId) (files : WorkspaceB) :
    fieldStatusB st on files = fieldStatus st on files.toW := by
  unfold fieldStatusB fieldStatus
  simp only [typedPathsB_eq, lookup_toW]
  rfl

end Mochi.Impl.Agent
