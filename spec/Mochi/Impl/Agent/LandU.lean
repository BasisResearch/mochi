import Mochi.Impl.Agent.Cli

/-!
# Landing on a base with a conflicted file it does not touch

`snapshot` keeps a live file only while the view's lines of it are clean, so on
a base with a conflicted file it removes that file and makes it again under a
new inode -- settling the conflict, with whichever side the workspace holds
winning. Only a resolve that names the conflict may do that, which is why
`undecided` refuses every landing from such a base.

`snapshotU` (`Impl/WorkspaceDefs.lean`) is `snapshot` against a *patched* view,
and the patch for a landing is built here:

* `leftAlone st W on`: the conflicted live files of base `on` that the
  workspace `W` still holds exactly as the base's first side -- the side
  `workspace new` and `refresh` write (`viewFilesAny`) -- each with the change
  that side is a snapshot of. Those are the files the landing does not touch.
* `sidePatch st la`: their keys, with that change's own line snapshot of each.
  A side is a landed change's clean `fileLines`, so this is an `RC` the store
  already holds; nothing is invented.
* `FView.patchP`: the view with those keys replaced. Empty patch, same view
  (`patchP_empty`), so a landing with nothing left alone runs exactly as before.
* `undecidedOn st la on named`: `undecided` less the files `la` leaves alone,
  which is the overlap-only gate. A tree conflict is never left alone: a
  conflicted tree is replaced entirely, so `undecidedOn` keeps all of those.

The `U` twins of the landing path follow, each equal to the one it twins when
`la` is empty (`..._nil`), so nothing proved about a landing changes except in
the new case.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-! ## The patch -/

abbrev SidePatch := Std.HashMap Path FRC

/-- The view with the snapshot at each key the patch answers for replaced by
the patch's. An empty patch is the view itself, cost and all. -/
def FView.patchP (v : FView) (P : SidePatch) : FView :=
  if P.isEmpty then v else { v with get := fun p => P[p]?.getD (v.get p) }

theorem FView.patchP_empty (v : FView) {P : SidePatch} (h : P.isEmpty = true) : v.patchP P = v := by
  unfold FView.patchP; rw [h]; rfl

/-- `doSnapshot` against the base view patched at the files the landing leaves
alone -- `snapshotU`, at the level the landing runs. -/
def FState.doSnapshotU (st : FState) (P : SidePatch) (W : Workspace) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) : Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := (v.patchP P).snapshot W cid deps ⟨agent, intent⟩ st.nextId rd
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- `doSnapshotU` for a landing that also sets modes: ONE change carrying both. -/
def FState.doSnapshotUFolded (st : FState) (P : SidePatch) (W : Workspace) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := ((v.patchP P).snapshot W cid deps ⟨agent, intent⟩ st.nextId rd).withModeEditsAt st.nextId ms
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- Nothing to fold is `doSnapshotU` itself. -/
theorem FState.doSnapshotUFolded_nil (st : FState) (P : SidePatch) (W : Workspace) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) :
    st.doSnapshotUFolded P W on agent intent rd [] = st.doSnapshotU P W on agent intent rd := by
  unfold FState.doSnapshotUFolded FState.doSnapshotU
  simp

/-- **Nothing left alone, the same snapshot.** -/
theorem doSnapshotU_empty {P : SidePatch} (h : P.isEmpty = true) (st : FState) (W : Workspace)
    (on : Option ChangeId) (agent intent : String) (rd : List (List String)) :
    st.doSnapshotU P W on agent intent rd = st.doSnapshot W on agent intent rd := by
  unfold FState.doSnapshotU FState.doSnapshot
  simp only [FView.patchP_empty _ h]
  rfl

end Mochi.Impl.Fast

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- The first side of a conflicted file: the change whose own snapshot of it
`checkoutActs` wrote into the workspace, and that snapshot's lines. -/
def sideFirst (st : FState) (f : Tree.Inode) : Option (ChangeId × List (Nat × Bytes)) :=
  (sides st f).head?.bind fun x => ((st.changeView x.1).fileLines f).map (x.1, ·)

/-- **The conflicted files of base `on` that the landing leaves alone**: live,
conflicted, and the workspace still holds the path with exactly the first
side's lines -- so the diff of that side against the workspace's text is empty
and the change says nothing about the file. -/
def leftAlone (st : FState) (W : Workspace) (on : Option ChangeId) : List (Tree.Inode × ChangeId) :=
  match on with
  | none => []
  | some n =>
    let v := st.changeView n
    let tops := (v.get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    let tc := treeConflicts tops
    fs.filterMap fun (f, p) =>
      if (v.fileLines f).isSome || tc.contains f then none else
      match sideFirst st f, W.lookup p with
      | some (i, ls), some bytes => if ls.map (·.2) == splitLines bytes then some (f, i) else none
      | _, _ => none

/-- The keys those files sit at, with the side's own line snapshot of each. -/
def sidePatch (st : FState) (la : List (Tree.Inode × ChangeId)) : SidePatch :=
  Std.HashMap.ofList (la.map fun x => (fileKey x.1, (st.changeView x.2).get (fileKey x.1)))

theorem sidePatch_nil (st : FState) : (sidePatch st []).isEmpty = true := rfl

/-- **The overlap-only gate**: the conflicts of a base, less the files the
landing leaves exactly as they are. A tree conflict is never among them --
`leftAlone` excludes an inode the tree conflicts on, because a conflicted tree
is replaced entirely -- so filtering by inode cannot drop one. -/
def undecidedOf (la : List (Tree.Inode × ChangeId)) (us : List (Nat × List String)) :
    List (Nat × List String) :=
  us.filter fun x => !la.any (·.1 == x.1)

theorem undecidedOf_nil (us : List (Nat × List String)) : undecidedOf [] us = us := by
  unfold undecidedOf
  simp

/-- `undecided` through `undecidedOf`. -/
def undecidedOn (st : FState) (la : List (Tree.Inode × ChangeId)) (on : Option ChangeId)
    (named : List String) : List (Nat × List String) :=
  undecidedOf la (undecided st on named)

/-- **With nothing left alone the gate is `undecided`**, so a landing from a
base whose conflicts it does touch is refused exactly as before. -/
theorem undecidedOn_nil (st : FState) (on : Option ChangeId) (named : List String) :
    undecidedOn st [] on named = undecided st on named := undecidedOf_nil _

/-- **A base with no conflict has nothing to leave alone**, so the gate and the
patch are both empty exactly where `undecided` is. -/
theorem leftAlone_nil (st : FState) (W : Workspace) (on : Option ChangeId)
    (h : undecided st on [] = []) : leftAlone st W on = [] := by
  unfold leftAlone
  cases on with
  | none => rfl
  | some n =>
    dsimp only
    refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨f, p⟩ := x
    cases hc : (((st.changeView n).fileLines f).isSome ||
        (treeConflicts ((st.changeView n).get treePath).treeOps.toList).contains f) with
    | true => rfl
    | false =>
      exfalso
      rw [Bool.or_eq_false_iff] at hc
      have hm : (f, p) ∈ undecided st (some n) [] := by
        unfold undecided
        dsimp only
        refine List.mem_append_left _ (List.mem_filter.2 ⟨hx, ?_⟩)
        have hn : ((st.changeView n).fileLines f).isNone = true := by
          cases hv : (st.changeView n).fileLines f with
          | none => rfl
          | some ls => rw [hv] at hc; exact absurd hc.1 (by simp)
        simp only [hn, List.contains_nil, Bool.not_false, Bool.and_self]
      rw [h] at hm
      exact List.not_mem_nil hm

/-! ## Recognising a landing on a conflicted base -/

/-- `priorLandingW` through `viewFilesAny`. A landing that leaves a conflicted
file alone leaves `main` conflicted, so `viewFiles` -- which is `none` whenever
any live file is conflicted -- cannot see the landing's own snapshot and would
make the retry check fail and a retried landing land twice. `viewFilesAny` is
the same workspace wherever `viewFiles` is defined (`viewFilesAny_clean`), and
is how `workspace new`, `workspace status` and `refresh` already present a
conflicted base. -/
def priorLandingWU (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : List (List String × Bytes)) : Option ChangeId :=
  let W := mkWorkspace files
  st.main.toList.find? fun i => match st.changes[i]? with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b &&
        (let F := viewFilesAny st (st.changeView i)
         F == W || (p4Shape F W && p4LandedOn st (pre i) i b files))
    | none => false

/-- `priorLanding` through `priorLandingWU`. -/
def priorLandingU (st : FState) (ag it : String) (b : Base) (files : List (List String × Bytes)) :
    Option ChangeId := priorLandingWU st (preSt st) ag it b files

/-- The lenient recognition of a prior landing of `files` agrees with the
strict one -- true of every state whose `main` has no conflicted file
(`priorLandingWU_eq`). -/
def PLAgrees (files : List (List String × Bytes)) : Prop :=
  ∀ (s : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base),
    priorLandingWU s pre ag it b files = priorLandingW s pre ag it b files

theorem find?_congr {α : Type} (f g : α → Bool) : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.find? f = l.find? g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.find?_cons, List.find?_cons, h x (List.mem_cons_self ..),
      find?_congr f g l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **With no conflicted file on `main`, the lenient check is the check.** -/
theorem priorLandingWU_eq (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : List (List String × Bytes))
    (h : ∀ i ∈ st.main.toList, ∃ F, viewFiles (st.changeView i) = some F) :
    priorLandingWU st pre ag it b files = priorLandingW st pre ag it b files := by
  unfold priorLandingWU priorLandingW
  refine find?_congr _ _ _ fun i hi => ?_
  obtain ⟨F, hF⟩ := h i hi
  rw [viewFilesAny_clean st _ hF, hF]
  rfl

/-! ## The landing path, twinned

Each twin takes the patch (or the list it is built from) and is the definition
it twins where that is empty, so every theorem about a landing that leaves
nothing alone still covers it.
-/

/-- `snapOn` against the patched view. -/
def snapOnU (st : FState) (P : SidePatch) (files : List (List String × Bytes))
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) : List Action :=
  if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotU P (mkWorkspace files) on ag it rd with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- `snapOnU` for a landing that also sets modes. -/
def snapOnUFolded (st : FState) (P : SidePatch) (files : List (List String × Bytes))
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotUFolded P (mkWorkspace files) on ag it rd ms with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- Nothing to fold is `snapOnU` itself. -/
theorem snapOnUFolded_nil (st : FState) (P : SidePatch) (files : List (List String × Bytes))
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapOnUFolded st P files on ag it rd [] = snapOnU st P files on ag it rd := by
  unfold snapOnUFolded snapOnU
  rw [FState.doSnapshotUFolded_nil]

theorem snapOnU_empty {P : SidePatch} (h : P.isEmpty = true) (st : FState)
    (files : List (List String × Bytes)) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : snapOnU st P files on ag it rd = snapOn st files on ag it rd := by
  unfold snapOnU snapOn
  rw [doSnapshotU_empty h]
  rfl

/-- `landStoreOn` through `snapOnU`. -/
def landStoreOnU (o l : Bytes) (st : FState) (P : SidePatch) (files : List (List String × Bytes))
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := snapOnU st P files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnU` for a landing that also sets modes. -/
def landStoreOnUFolded (o l : Bytes) (st : FState) (P : SidePatch) (files : List (List String × Bytes))
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnUFolded st P files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnU` itself. -/
theorem landStoreOnUFolded_nil (o l : Bytes) (st : FState) (P : SidePatch) (files : List (List String × Bytes))
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnUFolded o l st P files _dir ag it rd on cid [] = landStoreOnU o l st P files _dir ag it rd on cid := by
  unfold landStoreOnUFolded landStoreOnU
  rw [snapOnUFolded_nil]

theorem landStoreOnU_empty {P : SidePatch} (h : P.isEmpty = true) (o l : Bytes) (st : FState)
    (files : List (List String × Bytes)) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnU o l st P files dir ag it rd on cid = landStoreOn o l st files dir ag it rd on cid := by
  unfold landStoreOnU landStoreOn
  rw [snapOnU_empty h]
  rfl


/-- `landWithOn` through `landStoreOnU`. -/
def landWithOnU (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (P : SidePatch)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnU o l st P pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnU` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnUFolded (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (P : SidePatch)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnUFolded o l st P pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnU_empty {P : SidePatch} (h : P.isEmpty = true) (inp : Input) (json : Bool)
    (ws : String) (o l : Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOnU inp json ws o l st P dir ag it rd on cid extra pr =
      landWithOn inp json ws o l st dir ag it rd on cid extra pr := by
  unfold landWithOnU landWithOn
  rw [landStoreOnU_empty h]
  rfl


/-- `landCheckedOn` through `landWithOnU`, with P4's rewrite of the workspace
given rather than recomputed: the caller already needs it, because what the
landing leaves alone is decided against the workspace the snapshot will see
(`leftAlone`), not against `inp.files`. -/
def landCheckedOnU (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (P : SidePatch)
    (pr : List (List String × Bytes) × List (List String × String))
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    List Action :=
  let acts := landWithOnU inp json ws o l st P dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWU st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWU st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem landCheckedOnU_empty {P : SidePatch} (h : P.isEmpty = true) (inp : Input) (json : Bool)
    (ws : String) (o l : Bytes) (st : FState) (dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hpl : PLAgrees inp.files) :
    landCheckedOnU inp json ws o l st P (p4FilesOn st inp.files on) dir ag it rd b on cid extra =
      landCheckedOn inp json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnU landCheckedOn
  have hp := hpl
  unfold PLAgrees at hp
  simp only [landWithOnU_empty h, hp]
  rfl

/-! ## The gate, and the landing -/

/-- **`runAOnF` with the overlap-only gate**: a landing from a base with
conflicted files it leaves exactly as they are is no longer refused, and the
snapshot leaves them alone (`landCheckedOnU`). Everything else, `resolve`
included, is `runAOnF` -- a resolve already names the conflicts it settles. -/
def runAOnFU (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  let json := cmd.json
    match cmd with
    | .land ws ag it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        match priorLandingU st (ag.getD (wsId ws)) it b inp.files with
        | some c => retryActs inp json (wsId ws) dir o l b c fun _ _ _ _ => ([], [], exitOk)
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let pr := p4FilesOn st inp.files (baseOn st b).1
          let la := leftAlone st (mkWorkspace pr.1) (baseOn st b).1
          let us := undecidedOn st la (baseOn st b).1 []
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOnU inp json (wsId ws) o l st (sidePatch st la) pr dir (ag.getD (wsId ws)) it
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
    | cmd => runAOnF cmd inp o l st

/-- **With nothing left alone, `runAOnFU` is `runAOnF`.** -/
theorem runAOnFU_eq (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hla : ∀ b : Base, leftAlone st (mkWorkspace (p4FilesOn st inp.files (baseOn st b).1).1)
      (baseOn st b).1 = [])
    (hpl : PLAgrees inp.files) :
    runAOnFU cmd inp o l st = runAOnF cmd inp o l st := by
  have hp := hpl
  unfold PLAgrees at hp
  cases cmd <;>
    simp only [runAOnFU, runAOnF, hla, undecidedOn_nil, priorLandingU, priorLanding, hp,
      landCheckedOnU_empty (sidePatch_nil st) (hpl := hpl)] <;>
    rfl

end Mochi.Impl.Agent
