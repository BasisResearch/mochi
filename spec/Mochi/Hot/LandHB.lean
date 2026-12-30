import Mochi.Hot.ItemsC
import Mochi.Hot.BuiltRootsStream
import Mochi.Hot.ThunkedK
import Mochi.Hot.LandB
import Mochi.Hot.P4Shared
import Mochi.Hot.P4Array
import Mochi.Hot.DeclReadsV
import Mochi.Hot.LandDeclIndex

/-!
# The daemon's land handler over byte-array files (C27-S3)

`runAOnHK`'s land branch (the daemon's landing on the hot path) with the
workspace's files as byte arrays: `runLandHKB_eq` proves it is that branch on
the converted files. Every reader of the files on the way is the byte-array
version from `LandB.lean`, or (`buildReadsB`, `p4DroppedB`, `retryActsB`, the
hot store and reply steps) proved equal here.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `wsLines` with the files as byte arrays. -/
def wsLinesB (files : WorkspaceB) (p : List String) : Option (List Bytes) :=
  (files.lookup p).map fun b => splitLines b.toList

theorem wsLinesB_eq (files : WorkspaceB) : wsLinesB files = wsLines files.toW := by
  funext p
  unfold wsLinesB wsLines
  rw [lookup_toW]
  cases files.lookup p <;> rfl

/-- `buildReads` with the files as byte arrays. -/
def buildReadsB (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId) (rd : List (List String)) :
    List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList (fileAt v) (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRootsB (fileAt v) files) rd

/-- The same plan with one shared path/content cache per view. -/
def buildReadsBM (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId) (rd : List (List String)) :
    List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  let vc := fileCache v
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList vc.lookup (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRootsB vc.lookup files) rd

@[csimp] theorem buildReadsB_eq_M : @buildReadsB = @buildReadsBM := by
  funext inp files st on rd
  unfold buildReadsBM
  simp only [fileCache_lookup] <;> rfl


/-- Build roots without converting either side's line bytes into linked lists. -/
def buildReadsBA (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId)
    (rd : List (List String)) : List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  let vc := BuiltRootsStream.cache v
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList (fun p => (PathCache.lookup vc p).map (List.map ByteArray.toList)) (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  match BuiltRootsStream.rootsA (PathCache.lookup vc) files with
  | [] => []
  | roots => graphReads (parseGraph inp.imports) roots rd

theorem buildReadsBA_eq (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId)
    (rd : List (List String)) : buildReadsBA inp files st on rd = buildReadsBM inp files st on rd := by
  unfold buildReadsBA buildReadsBM
  simp only [BuiltRootsStream.rootsA_eq, BuiltRootsStream.roots_eq,
    BuiltRootsStream.cache_lookup, fileCache_lookup]
  congr 1
  split <;> try rfl
  split <;> simp_all only [graphReads, importClosure, List.flatMap_nil, List.filter_nil, List.foldl_nil]

@[csimp] theorem buildReadsBM_eq_A : @buildReadsBM = @buildReadsBA := by
  funext inp files st on rd
  exact (buildReadsBA_eq inp files st on rd).symm

#print axioms buildReadsBA_eq

theorem buildReadsB_eq (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId)
    (rd : List (List String)) : buildReadsB inp files st on rd = buildReads { inp with files := files.toW } st on rd := by
  unfold buildReadsB buildReads
  simp only [builtRootsB_eq, wsLinesB_eq]
  rfl

/-- `p4Dropped` with the files as byte arrays. -/
def p4DroppedB (st : FState) (pre : ChangeId → Option FState) (files : WorkspaceB) (b : Base) (c : ChangeId) :
    List (List String × String) :=
  if (match viewFilesB (st.changeView c) with
      | some F => eqWB F (mkWorkspaceB files)
      | none => false) then [] else
  match pre c with
  | some s0 => (p4OnB s0 files (baseOn s0 b).1).2
  | none => []

theorem p4DroppedB_eq (st : FState) (pre : ChangeId → Option FState) (files : WorkspaceB) (b : Base) (c : ChangeId) :
    p4DroppedB st pre files b c = p4Dropped st pre files.toW b c := by
  unfold p4DroppedB p4Dropped
  have hd : (match viewFilesB (st.changeView c) with
      | some F => eqWB F (mkWorkspaceB files)
      | none => false) = (viewFiles (st.changeView c) == some (mkWorkspace files.toW)) := by
    rw [← viewFilesB_eq, ← mkWorkspaceB_toW]
    cases viewFilesB (st.changeView c) with
    | none => rfl
    | some F => simp only [Option.map_some, eqWB_eq]; rfl
  rw [hd]
  split
  · rfl
  · cases pre c with
    | none => rfl
    | some s0 => exact congrArg (·.2) (p4OnB_eq s0 files (baseOn s0 b).1)

/-- `retryActs` with the files as byte arrays. -/
def retryActsB (inp : Input) (files : WorkspaceB) (json : Bool) (ws dir : String) (o l : Bytes) (b : Base) (c : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let p := storePrefix o l c
  (if json then [] else match b with
    | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
    | .head _ => [say s!"change {c} landed\n"]) ++
  landReply inp json ws dir c extra
    (match FState.load p.1 p.2 with
     | .ok st => p4DroppedB st (preSt st) files b c
     | .error _ => []) true p.1 p.2

theorem retryActsB_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws dir : String) (o l : Bytes) (b : Base)
    (c : ChangeId) (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    retryActsB inp files json ws dir o l b c extra = retryActs { inp with files := files.toW } json ws dir o l b c extra := by
  unfold retryActsB retryActs retryDropped
  dsimp only
  cases FState.load (storePrefix o l c).1 (storePrefix o l c).2 with
  | error e => rfl
  | ok st => simp only [p4DroppedB_eq]; rfl

/-- `landStoreOnK` with the files as byte arrays. -/
def landStoreOnKB (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := snapOnB st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnKB` for a landing that also sets modes. -/
def landStoreOnKBFolded (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnBFolded st files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnKB` itself. -/
theorem landStoreOnKBFolded_nil (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKBFolded o l st files _dir ag it rd on cid [] = landStoreOnKB o l st files _dir ag it rd on cid := by
  unfold landStoreOnKBFolded landStoreOnKB
  rw [snapOnBFolded_nil]

theorem landStoreOnKB_eq (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKB o l st files dir ag it rd on cid = landStoreOnK o l st files.toW dir ag it rd on cid := by
  unfold landStoreOnKB landStoreOnK
  rw [snapOnB_eq]
  rfl

/-- `landWithOnHK` with the files as byte arrays. -/
def landWithOnHKB (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let sa := landStoreOnKB o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnHKB` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHKBFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKBFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnHKB_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) :
    landWithOnHKB inp json ws o l st dir ag it rd on cid extra pr =
      landWithOnHK inp json ws o l st dir ag it rd on cid extra (pr.1.toW, pr.2) := by
  unfold landWithOnHKB landWithOnHK
  rw [landStoreOnKB_eq]
  rfl

/-- `landCheckedOnHK` with the files as byte arrays. -/
def landCheckedOnHKB (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4OnB st files on
  let acts := landWithOnHKB inp json ws o l st dir ag it rd on cid extra pr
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

theorem landCheckedOnHKB_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnHKB inp files json ws o l st dir ag it rd b on cid extra =
      landCheckedOnHK { inp with files := files.toW } json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnHKB landCheckedOnHK
  dsimp only
  rw [landWithOnHKB_eq, p4FilesOn_eq_p4On, ← p4OnB_eq]
  simp only [priorLandingWB_eq]
  rfl

/-- `staleVia` with the files as byte arrays. -/
def staleViaB (inp : Input) (files : WorkspaceB) (st : FState) (r : Report) : List (List String × List (List String)) :=
  if inp.imports.isEmpty || Flag.stale ∉ r.flags then [] else
  match Base.parse inp.base with
  | none => []
  | some b =>
    let v := match (baseOn st b).1 with | some n => st.changeView n | none => st.headView
    let roots := builtRootsB (fileAt v) files
    let direct := parseReads inp.reads
    let g := parseGraph inp.imports
    -- the stale keys as paths, from the head's tree only (not the store: `landExtra_thin`)
    let src := srcWith st []
    let qs := (r.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPath src)
    (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
      fun q => (importChain g roots q).map (q, ·)

/-- The same plan with one shared path/content cache per view. -/
def staleViaBM (inp : Input) (files : WorkspaceB) (st : FState) (r : Report) : List (List String × List (List String)) :=
  if inp.imports.isEmpty || Flag.stale ∉ r.flags then [] else
  match Base.parse inp.base with
  | none => []
  | some b =>
    let v := match (baseOn st b).1 with | some n => st.changeView n | none => st.headView
    let vc := fileCache v
    let roots := builtRootsB vc.lookup files
    let direct := parseReads inp.reads
    let g := parseGraph inp.imports
    -- the stale keys as paths, from the head's tree only (not the store: `landExtra_thin`)
    let src := srcWith st []
    let qs := (r.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPath src)
    (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
      fun q => (importChain g roots q).map (q, ·)

@[csimp] theorem staleViaB_eq_M : @staleViaB = @staleViaBM := by
  funext inp files st r
  unfold staleViaBM
  simp only [fileCache_lookup] <;> rfl

/-- The same plan again with `main`'s live files built once instead of once per
key (`staleViaBM_eq_H`).

`keyPath src` reaches `Api.pathOf`, which is `(Repo.files src).bind (·.lookup f)`,
and `Repo.files src` flattens the whole tree and rebuilds the live-file list on
**every** key before doing a linear lookup. On change 1920 of a production clone
that is six keys against a 13,068-op tree, six full flattens: measured
`staleViaB` 5,377 ms against 2,520 ms here, and the `landExtra` callback that
contains it 5,584 ms against 2,832 ms, both inside one process.

`keyPathQ` already takes the live-file list as an argument and `keyPathQ_eq`
already proves it is `keyPath`, so this needs no new lemma about paths -- only
the equality below, beside the plan it replaces. -/
def staleViaBH (inp : Input) (files : WorkspaceB) (st : FState) (r : Report) : List (List String × List (List String)) :=
  if inp.imports.isEmpty || Flag.stale ∉ r.flags then [] else
  match Base.parse inp.base with
  | none => []
  | some b =>
    let v := match (baseOn st b).1 with | some n => st.changeView n | none => st.headView
    let vc := fileCache v
    let roots := builtRootsB vc.lookup files
    let direct := parseReads inp.reads
    let g := parseGraph inp.imports
    let src := srcWith st []
    let fo := Repo.files src
    let qs := (r.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPathQ src fo)
    (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
      fun q => (importChain g roots q).map (q, ·)

/-- **The same stale-import chains.** -/
theorem staleViaBM_eq_H : @staleViaBM = @staleViaBH := by
  funext inp files st r
  unfold staleViaBM staleViaBH
  simp only [keyPathQ_eq]

#print axioms staleViaBM_eq_H


theorem staleViaB_eq (inp : Input) (files : WorkspaceB) (st : FState) (r : Report) :
    staleViaB inp files st r = staleVia { inp with files := files.toW } st r := by
  unfold staleViaB staleVia
  simp only [builtRootsB_eq]
  rfl

/-- `withFields` with the files as byte arrays. -/
def withFieldsB (inp : Input) (files : WorkspaceB) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat :=
  fun st S c r =>
    let (ev, xj, code) := extra st S c r
    let fieldStr : Fields.Key → String := fun k => ".".intercalate k
    let valS : Option Fields.Val → String := fun v => v.getD "removed"
    let valJ : Option Fields.Val → J := fun v => match v with | none => .null | some x => .str x
    let fcJ : J := .arr (fc.map fun (p, ks) => .obj
      [("path", .str (pathStr p)),
       ("fields", .arr (ks.map fun (k, a, b) => .obj
         [("field", .str (fieldStr k)), ("main", valJ a), ("mine", valJ b)]))])
    -- the board's values are whole task fields: name the field, not its text
    let conflictLine := fun (p : List String) (k : Fields.Key) (a b : Option Fields.Val) =>
      if isBoard p then
        match k with
        | [i] => s!"field conflict: {pathStr p} task {i} (removed on one side, changed on the other)\n"
        | [i, n] => s!"field conflict: {pathStr p} task {i} field {n} (changed on both sides)\n"
        | _ => s!"field conflict: {pathStr p} {fieldStr k}\n"
      else s!"field conflict: {pathStr p} {fieldStr k} (main {valS a}, yours {valS b})\n"
    let texts : List String := if json then [] else
      (fc.flatMap fun (p, ks) => ks.map fun (k, a, b) => conflictLine p k a b) ++
      (un.map fun p => s!"{pathStr p} did not parse as a typed file; merged as lines\n") ++
      -- C15b-D1: the import edge that made it stale
      (staleViaB inp files st r).map (fun (_, ch) =>
        s!"stale through imports: {" → ".intercalate (ch.map pathStr)} (the last changed on main since your base)\n") ++
      -- C15d: a line conflict whose fields merge cleanly (the client's follow-up asks for it)
      (if Flag.conflicted ∈ r.flags then
        mg.map fun (p, _) => s!"field merge: {pathStr p} merges cleanly by field\n" else [])
    (ev ++ texts.map say ++
      (if fc.isEmpty then [] else
        [event inp.now "field_conflict" [("workspace", .str c.info.agent),
          ("change", .num c.id), ("paths", fcJ)]]),
     xj ++ [("stale_via", .arr ((staleViaB inp files st r).map fun (q, ch) => .obj
              [("path", .str (pathStr q)), ("via", .arr (ch.map fun p => .str (pathStr p)))])),
            ("field_conflicts", fcJ),
            ("field_unparsed", .arr (un.map fun p => .str (pathStr p))),
            -- the typed merge of each clean typed path: what a resolver writes
            ("field_merged", .arr (mg.map fun (p, t) => .obj
              [("path", .str (pathStr p)), ("text", .str t)]))],
     max code (if fc.isEmpty then exitOk else exitFlagged))

theorem withFieldsB_eq (inp : Input) (files : WorkspaceB) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    withFieldsB inp files json fc un mg extra = withFields { inp with files := files.toW } json fc un mg extra := by
  unfold withFieldsB withFields
  simp only [staleViaB_eq]
  rfl

/-- **`runAOnHK`'s land branch with the files as byte arrays.** -/
def runLandHKB (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    match priorLandingWB st (preSt st) (ag.getD (wsId ws)) it b files with
    | some c => retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk)
    | none =>
    if !(baseOn st b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files st (baseOn st b).1 rd
      let fs := fieldStatusB st (baseOn st b).1 files
      let us := undecided st (baseOn st b).1 []
      if !us.isEmpty then failA json (undecidedMsg us) else
      landCheckedOnHKB inp files json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
        b (baseOn st b).1 st.nextChange
        (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))

theorem runLandHKB_eq (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (st : FState) :
    runLandHKB inp files ws ag it rd json o l st =
      runAOnHK (.land ws ag it rd json) { inp with files := files.toW } o l st := by
  unfold runLandHKB runAOnHK
  dsimp only
  simp only [priorLanding, priorLandingWB_eq, retryActsB_eq, buildReadsB_eq, fieldStatusB_eq,
    landCheckedOnHKB_eq, withFieldsB_eq, ACmd.json]
  rfl

end Mochi.Impl.Agent
