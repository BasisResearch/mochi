import Mochi.Hot.RefreshReads
import Mochi.Impl.Agent.RecreatedShared
import Mochi.Hot.RefreshSnapshotArray

/-! Refresh needs the open landing ids for one workspace, rather than the
rendered file/tree/dropped-edit items in a complete conflicts report. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json BuiltInv BuiltMain

def openItemFor (w : String) (it : Item) : Bool :=
  it.isOpen && it.id.startsWith "L" &&
    (match it.json with
     | .obj fs => match fs.lookup "workspace" with
       | some (.str x) => x == w
       | _ => false
     | _ => false)

theorem filterFalseRows {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, ih]

theorem fileItem_not_openFor (w : String) (f : Nat) (p : List String) :
    openItemFor w (fileItem f p) = false := by
  simp [openItemFor, fileItem, List.lookup]

theorem treeItem_not_openFor (w : String) (src : Repo.Src) (f : Nat) :
    openItemFor w (treeItem src f) = false := by
  simp [openItemFor, treeItem, List.lookup]

theorem droppedItem_not_openFor (w : String) (src : Repo.Src) (f : Nat) (cs : List ChangeId) :
    openItemFor w (droppedItem src f cs) = false := by
  simp [openItemFor, droppedItem, List.lookup]

def chooseOpenFor (w : String) (it : Item) : Option String :=
  if openItemFor w it then some it.id else none

theorem chooseOpenFor_list (w : String) (its : List Item) :
    its.filterMap (chooseOpenFor w) = (its.filter (openItemFor w)).map (·.id) := by
  induction its with
  | nil => rfl
  | cons it its ih =>
    simp only [List.filterMap_cons, List.filter_cons, chooseOpenFor]
    split <;> simp_all

/-- Project the existing landing item before rendering. Match the workspace
first, then reuse its unchanged stale/conflict/open computation. -/
def openLandingOnW (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (SW : List (Change R × WS)) (M : List ChangeId)
    (reach : ChangeId → ChangeId → Bool) (tc : List Nat) (w : String) (i : ChangeId) (fs : List Flag) : Option String := do
  let c ← S.find? (·.id == i)
  if c.info.agent != w then none else
  let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads) (reach c.id)
  let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !tc.isEmpty))
  if (staleOpen || confOpen) && (s!"L{i}").startsWith "L" && c.info.agent == w then some s!"L{i}" else none

theorem openLandingOnW_eq (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (SW : List (Change R × WS)) (M : List ChangeId)
    (reach : ChangeId → ChangeId → Bool) (tc : List Nat) (w : String) (i : ChangeId) (fs : List Flag) :
    openLandingOnW src fo cf dr S SW M reach tc w i fs =
      (landingItemOnW src fo cf dr S SW M reach tc i fs).bind (chooseOpenFor w) := by
  unfold openLandingOnW landingItemOnW
  cases hf : S.find? (·.id == i) with
  | none => rfl
  | some c =>
    by_cases hw : c.info.agent == w
    · have he : c.info.agent = w := beq_iff_eq.mp hw
      simp [chooseOpenFor, openItemFor, List.lookup, hw, he, List.contains_iff_mem]
      simp only [he]
      have hc (xs : List Nat) (n : Nat) : xs.contains n = decide (n ∈ xs) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, decide_eq_true_eq]
      simp only [hc]
      rfl
    · simp [chooseOpenFor, openItemFor, List.lookup, hw, List.contains_iff_mem]

def openRowsWith (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R))
    (w : String) : List String :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let cs := Repo.conflicts src
  let es := depPairs S
  let reach := checkedReach es (adjOf es) (S.length + 1) (descendingEdges es)
  let cf := conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
  let dr := droppedHW src
  let SW := S.map fun c' => (c', wsOf c')
  let tc := treeConflicts src.tree
  rows.filterMap fun (i, fs) => openLandingOnW src fo cf dr S SW M reach tc w i fs

theorem openRowsWith_eq (rows : List (ChangeId × List Flag)) (st : FState)
    (S : List (Change R)) (w : String) :
    openRowsWith rows st S w =
      (match itemsWithV rows st S with
       | .ok its => (its.filter (openItemFor w)).map (·.id)
       | .error _ => []) := by
  simp only [openRowsWith, openLandingOnW_eq, ← List.filterMap_filterMap, chooseOpenFor_list]
  simp only [itemsWithV, List.filter_append, List.filter_map, Function.comp_def,
    fileItem_not_openFor, treeItem_not_openFor, droppedItem_not_openFor,
    filterFalseRows, List.map_nil, List.nil_append]

def openLandingOnY (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (SW : List (Change R × WS)) (M : List ChangeId)
    (es : List (Nat × Nat)) (descending : Bool) (anc : ChangeId → Option (Std.HashSet Nat))
    (reach : ChangeId → ChangeId → Bool) (tc : List Nat) (w : String) (i : ChangeId) (fs : List Flag) : Option String := do
  let c ← S.find? (·.id == i)
  if c.info.agent != w then none else
  let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads) (reachAt es descending c.id (anc c.id))
  let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !tc.isEmpty))
  if (staleOpen || confOpen) && (s!"L{i}").startsWith "L" && c.info.agent == w then some s!"L{i}" else none


theorem openLandingOnY_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (S : List (Change R))
    (SW : List (Change R × WS)) (M : List ChangeId) (es : List (Nat × Nat))
    (adj : Std.HashMap Nat (List Nat)) (n : Nat) (descending : Bool)
    (tc : List Nat) (w : String) (i : ChangeId) (fs : List Flag) :
    openLandingOnY src fo cf dr S SW M es descending (ancOf adj n)
        (checkedReach es adj n descending) tc w i fs =
      openLandingOnW src fo cf dr S SW M (checkedReach es adj n descending) tc w i fs := by
  unfold openLandingOnY openLandingOnW
  simp only [reachAt_eq]

def openRowsWithY (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R))
    (w : String) : List String :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let cs := Repo.conflicts src
  let es := depPairs S
  let descending := descendingEdges es
  let adj := adjOf es
  let reach := checkedReach es adj (S.length + 1) descending
  let anc := ancOf adj (S.length + 1)
  let cf := conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
  let dr := droppedHW src
  let SW := S.map fun c' => (c', wsOf c')
  let tc := treeConflicts src.tree
  rows.filterMap fun (i, fs) => openLandingOnY src fo cf dr S SW M es descending anc reach tc w i fs


/-- Retain itemsc's landed per-row ancestor sharing in the projection too. -/
@[csimp] theorem openRowsWith_eq_Y : @openRowsWith = @openRowsWithY := by
  funext rows st S w
  simp only [openRowsWith, openRowsWithY, openLandingOnY_eq]


/-! The conflict side of the projection, forced only when a row that is this
workspace's is actually conflicted.

`openRowsWithY` binds `Repo.conflicts`, `droppedHW` and `treeConflicts` -- three
whole-store scans -- before folding the flags table, but `openLandingOnY` reads
them only inside `Flag.conflicted ∈ fs && (cf.any .. || dr.any .. || (treePath ∈
c.writes && !tc.isEmpty))`, and only after the row's change matched the
workspace. On a copy of production at change 1145 those three cost 2,160 ms,
2,853 ms and 868 ms and all three returned empty.

These live here rather than in a module of their own because `openOfRows` is
compiled in this file: a `csimp` in a later module cannot rewrite a call site
already compiled in this one (measured -- with the twin in its own module the
emitted `openOfRows` still called `openRowsWithY`, and the cut did nothing). -/

/-- `openLandingOnY` with the conflict-side lists behind thunks. -/
def openLandingOnZ (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : Thunk (List (Nat × List String))) (dr : Thunk (List (Nat × List ChangeId)))
    (S : List (Change R)) (SW : List (Change R × WS)) (M : List ChangeId)
    (es : List (Nat × Nat)) (descending : Bool) (anc : ChangeId → Option (Std.HashSet Nat))
    (reach : ChangeId → ChangeId → Bool) (tc : Thunk (List Nat)) (w : String) (i : ChangeId)
    (fs : List Flag) : Option String := do
  let c ← S.find? (·.id == i)
  if c.info.agent != w then none else
  let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads) (reachAt es descending c.id (anc c.id))
  let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.get.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.get.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !tc.get.isEmpty))
  if (staleOpen || confOpen) && (s!"L{i}").startsWith "L" && c.info.agent == w then some s!"L{i}" else none

theorem openLandingOnZ_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (S : List (Change R))
    (SW : List (Change R × WS)) (M : List ChangeId) (es : List (Nat × Nat)) (descending : Bool)
    (anc : ChangeId → Option (Std.HashSet Nat)) (reach : ChangeId → ChangeId → Bool)
    (tc : List Nat) (w : String) (i : ChangeId) (fs : List Flag) :
    openLandingOnZ src fo (Thunk.pure cf) (Thunk.pure dr) S SW M es descending anc reach
        (Thunk.pure tc) w i fs =
      openLandingOnY src fo cf dr S SW M es descending anc reach tc w i fs := rfl

/-- `openRowsWithY` with the three conflict-side scans kept in thunks. -/
def openRowsWithZ (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R))
    (w : String) : List String :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let es := depPairs S
  let descending := descendingEdges es
  let adj := adjOf es
  let reach := checkedReach es adj (S.length + 1) descending
  let anc := ancOf adj (S.length + 1)
  let cf := Thunk.mk fun _ =>
    let cs := Repo.conflicts src
    conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
  let dr := Thunk.mk fun _ => droppedHW src
  let SW := S.map fun c' => (c', wsOf c')
  let tc := Thunk.mk fun _ => treeConflicts src.tree
  rows.filterMap fun (i, fs) => openLandingOnZ src fo cf dr S SW M es descending anc reach tc w i fs

/-- **The projection's value is unchanged**: the thunks hold exactly the lists
`openRowsWithY` binds, so the two are definitionally equal. -/
@[csimp] theorem openRowsWithY_eq_Z : @openRowsWithY = @openRowsWithZ := by
  funext rows st S w
  rfl

def openOfRows (rows : List (ChangeId × List Flag)) (st : FState) (w : String) : List String :=
  openRowsWith rows st (Thin.storeOfT st) w

theorem openOfRows_eq (rows : List (ChangeId × List Flag)) (st : FState) (w : String) :
    openOfRows rows st w = openOfI (itemsC rows) st w := by
  rw [itemsC_eq_itemsW]
  simp only [openOfRows, openOfI, itemsW, itemsWithW_eq_V, openRowsWith_eq, openItemFor]
  rfl

def refreshOnFIKRows (rows : List (ChangeId × List Flag)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  -- conflicts on the base or on main (`undecided`): replaying the workspace's edits on a
  -- conflicted base would re-create each conflicted file from the workspace's side, and moving
  -- a workspace with edits onto a conflicted main would leave them unlandable until it is
  -- resolved; so a workspace with edits is refused, one with none moves by sync
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    if mine != viewFilesAny st (st.changeView n) then
      if us.isEmpty then refuseOpen json (wsId ws) uh else
      failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
        ", ".intercalate (us.map fun (f, p) => s!"F{f} {pathStr p}") ++
        ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
        wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
    else if !((parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p).isEmpty then
      failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
    else
      syncActs dir inp.files (viewFilesAny st (st.changeView h)) ++
      refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
      (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
          ("base", .num h), ("conflicted", .arr (uh.map fun (_, p) => .str (pathStr p))), ("exit", .num exitOk)])]
       else [say s!"workspace {wsId ws} moved from change {n} to change {h} (it had no edits)\n"] ++
         uh.map fun (_, p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
      [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]
  else
  let sa := landStoreOnK o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfterK rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := LogF.srcH st2
      let fo2 := Repo.files src2
      let (_, sds) := reportHunksV st2 src2 fo2 c r
      let cs := r.conflicts.map (showKeyV src2 fo2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOfC st2 i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabelC st2 i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := headConflictPaths st2
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := dropView W0 inp.files (fun p => (nc.lookup p).map joinLines) lost
    let kept := keptEdits inp.files (fun p => (nc.lookup p).map joinLines) W1
    let W := W1 ++ kept
    let keptP := kept.map (·.1)
    let moved := (parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p
    if !moved.isEmpty then
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
    else
    let src := LogF.srcH st
    let fo := Thunk.mk fun _ => Repo.files src
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then c0.reads.filterMap fun k => keyPathV src fo.get k else []).getD []
    let ch := changedCaches nc hc
    let shown := ch.filter (· ∈ based)
    let others := ch.filter (· ∉ based)
    let hs := shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))
    let opn := openOfRows rows st (wsId ws)
    syncActs dir inp.files W ++
    refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
    (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
        ("base", .num h),
        ("changed", .arr (hs.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])),
        ("also_changed", .arr (others.map fun p => .str (pathStr p))),
        ("kept", .arr (keptP.map fun p => .str (pathStr p))),
        ("open", .arr (opn.map .str)), ("conflicted", .arr (hconf.map fun p => .str (pathStr p))),
        ("exit", .num exitOk)])]
     else [say s!"workspace {wsId ws} moved from change {n} to change {h}, keeping its edits\n"] ++
      hconf.map (fun p => say s!"conflicted on main: {pathStr p} (your workspace has one side; mochi conflicts)\n") ++
      hs.map (fun (p, d) => say s!"--- {pathStr p}: changed (your last read -> main)\n{d}\n") ++
      (if others.isEmpty then [] else [say s!"also changed: {", ".intercalate (others.map pathStr)}\n"]) ++
      (if keptP.isEmpty then [] else
        [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base; land them (mochi land) to open them as conflict items, or delete the file if main's removal is right\n"]) ++
      (if opn.isEmpty then [] else
        [say s!"next: run your tests here, then mochi resolve {" ".intercalate opn} --workspace {wsId ws}\n"])) ++
    [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]

/-- Share both file-conflict lists and every historical tree-conflict path. -/

theorem refreshOnFIKRows_eq (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n h : ChangeId) :
    refreshOnFIKRows rows rep inp json ws o l st n h =
      refreshOnFIKShared (itemsC rows) rep inp json ws o l st n h := by
  simp only [refreshOnFIKRows, refreshOnFIKShared, openOfRows_eq]
  rfl

#print axioms openLandingOnY_eq
#print axioms openRowsWith_eq_Y
#print axioms openRowsWith_eq
#print axioms openOfRows_eq
#print axioms refreshOnFIKRows_eq

end Mochi.Impl.Agent
