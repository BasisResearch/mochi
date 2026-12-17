import Mochi.Foot.RefreshBytes
import Mochi.Foot.Reads
import Mochi.Foot.ReportRead
import Mochi.Foot.RefreshPaths
import Mochi.Hot.LiveConflicts

namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

theorem src_head {R : Rd} {s : FState} (hR : R.Agrees s) : ReplyRd.src R [] = LogF.srcH s := by
  rw [ReplyRd.src_eq hR]
  rfl

theorem conflicts_head {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv) :
    conflictFilesOn (readSource R (readStore R)) = conflictFilesH s := by
  rw [readStore_eq hR, readSource_eq hR I]
  unfold conflictFilesOn conflictFilesH
  rw [BlameF.conflictsF_eq]
  rfl

theorem conflicts_lenient_head {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv) :
    conflictFilesLenientOn (readSource R (readStore R)) = conflictFilesLenientH s := by
  rw [readStore_eq hR, readSource_eq hR I]
  unfold conflictFilesLenientOn conflictFilesLenientH
  rw [BlameF.conflictsF_eq]
  rfl

/-- Filter to live inodes before reading a document, and avoid the range list. -/
def conflictsFast (src : Repo.Src) : List Nat :=
  match Repo.files src with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    BlameF.rangeFilter (fun f => live.contains f && (src.doc f).isNone) (BuiltBase.nidOf src.store) []
  | none => BlameF.rangeFilter (fun f => (src.doc f).isNone) (BuiltBase.nidOf src.store) []

theorem conflictsFast_eq (src : Repo.Src) : conflictsFast src = Repo.conflicts src := by
  unfold conflictsFast Repo.conflicts Repo.conflictedInodes
  cases Repo.files src with
  | none => simp only [BlameF.rangeFilter_eq, List.append_nil]
  | some fs =>
    simp only [BlameF.rangeFilter_eq, List.append_nil, List.filter_filter]
    apply List.filter_congr
    intro f _
    rw [LogF.contains_ofList_iff]
    have : (fs.any fun x => x.1 == f) = decide (f ∈ fs.map (·.1)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true, List.mem_map]
      simp only [beq_iff_eq]
    rw [this, Bool.and_comm]


@[csimp] theorem conflictsFast_eq_live : @conflictsFast = @LiveConflicts.conflicts := by
  funext src
  rw [conflictsFast_eq, LiveConflicts.conflicts_eq]

/-- Check conflict bounds directly over compact changes, without expanding a global store. -/
def nidRead (R : Rd) : Nat :=
  R.storeOrder.toList.foldl (fun m i => match R.obj i with
    | some o => o.edits.foldl BlameF.editMax m
    | none => m) 0 + 1

theorem nidRead_eq (R : Rd) : nidRead R = BuiltBase.nidOf (readStore R) := by
  unfold nidRead readStore BuiltBase.nidOf BlameF.editMax
  simp only [List.foldl_flatMap, List.foldl_filterMap]
  congr 1
  apply congrArg (fun f => R.storeOrder.toList.foldl f 0)
  funext m i
  cases R.obj i with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Thin.expandT, List.foldl_map]


def conflictsRead (R : Rd) : List Nat :=
  let src := readSource R []
  match Repo.files src with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    BlameF.rangeFilter (fun f => live.contains f && (src.doc f).isNone) (nidRead R) []
  | none => BlameF.rangeFilter (fun f => (src.doc f).isNone) (nidRead R) []

theorem conflictsRead_eq (R : Rd) :
    conflictsRead R = conflictsFast (readSource R (readStore R)) := by
  unfold conflictsRead conflictsFast
  rw [nidRead_eq]
  rfl

def conflictFilesRead (R : Rd) : List (Nat × List String) :=
  (conflictsRead R).filterMap fun f => (Api.pathOf (readSource R []) f).map (f, ·)

theorem conflictFilesRead_eq (R : Rd) :
    conflictFilesRead R = conflictFilesOn (readSource R (readStore R)) := by
  unfold conflictFilesRead conflictFilesOn
  rw [conflictsRead_eq, conflictsFast_eq]
  rfl

def conflictFilesLenientRead (R : Rd) : List (Nat × List String) :=
  let src := readSource R []
  match Repo.files src with
  | some _ => []
  | none =>
    let t := lenientTree src.tree
    (conflictsRead R).filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f, ·)

theorem conflictFilesLenientRead_eq (R : Rd) :
    conflictFilesLenientRead R = conflictFilesLenientOn (readSource R (readStore R)) := by
  unfold conflictFilesLenientRead conflictFilesLenientOn
  rw [conflictsRead_eq, conflictsFast_eq]
  rfl

def conflictFilesFast (src : Repo.Src) : List (Nat × List String) :=
  (conflictsFast src).filterMap fun f => (Api.pathOf src f).map (f, ·)

theorem conflictFilesFast_eq (src : Repo.Src) : conflictFilesFast src = conflictFilesOn src := by
  rw [conflictFilesFast, conflictsFast_eq]
  rfl

def conflictFilesLenientFast (src : Repo.Src) : List (Nat × List String) :=
  match Repo.files src with
  | some _ => []
  | none =>
    let t := lenientTree src.tree
    (conflictsFast src).filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f, ·)

theorem conflictFilesLenientFast_eq (src : Repo.Src) :
    conflictFilesLenientFast src = conflictFilesLenientOn src := by
  unfold conflictFilesLenientFast conflictFilesLenientOn
  rw [conflictsFast_eq]
  rfl

@[csimp] theorem conflictFilesOn_eq_fast : @conflictFilesOn = @conflictFilesFast := by
  funext src
  exact (conflictFilesFast_eq src).symm

@[csimp] theorem conflictFilesLenientOn_eq_fast : @conflictFilesLenientOn = @conflictFilesLenientFast := by
  funext src
  exact (conflictFilesLenientFast_eq src).symm

/-- P7's item producer, with the same early live-inode filter. -/
def readItemsFast (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let S := readStore R
  let src := readSource R S
  let M := R.main.toList
  let fo := Repo.files src
  let es := depPairs S
  let reach := reachA (adjOf es) (S.length + 1) es
  let cf := conflictFilesFast src ++ conflictFilesLenientFast src
  let dr := readDropped src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    (treeConflicts src.tree).eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnQ src fo cf dr S M reach i fs)

/-! ## The tree's conflicts, once per refresh

`landingItemOnQ` asks `treeConflicts src.tree` twice for **every flagged landing**:
once for `confOpen` and once for `openBy`. On a loaded state that list is cheap, and
`Hot/ItemsC`'s `itemsWithW` already hoists it (`tc`, C27-R-itemscost). The mapped
reader pays for it: traced on a production clone frozen at 1421 (1,421 landings, 225
flagged), one `mochi refresh` entered `treeConflictsG` **143 times for 42.5 s** and had
not finished when the server's 600 s cap refused it, while the same refresh on the
loaded daemon took 28 s (C27-S4-P0-prod-clone-matrix).

So this is `readItemsFast` with the same hoist, through the variant that already takes
the list as a parameter and is already proved equal to the per-row one
(`landingItemOnW`, `landingItemOnW_eq`): the tree's conflicts are computed once per
request and handed to every row. The `csimp` is declared before `readItems_eq_fast`
below so that the compiled `readItems` -- which is what the mapped refresh, conflicts
and status all call -- reaches this one. -/
def readItemsFastT (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let S := readStore R
  let src := readSource R S
  let M := R.main.toList
  let fo := Repo.files src
  let es := depPairs S
  let reach := reachA (adjOf es) (S.length + 1) es
  let cf := conflictFilesFast src ++ conflictFilesLenientFast src
  let dr := readDropped src
  let SW := S.map fun c' => (c', wsOf c')
  let tc := treeConflicts src.tree
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnW src fo cf dr S SW M reach tc i fs)

/-- **The same items, for any reader and any rows.** -/
theorem readItemsFastT_eq (R : Rd) (rows : List (ChangeId × List Flag)) :
    readItemsFastT R rows = readItemsFast R rows := by
  unfold readItemsFastT readItemsFast
  simp only [landingItemOnW_eq]

theorem readItemsFast_eq_T : @readItemsFast = @readItemsFastT := by
  funext R rows
  exact (readItemsFastT_eq R rows).symm

/-! ## Every change's reads as sets, once per refresh

What was left after the tree-conflicts hoist is the resolver: for a flagged landing,
`resolvedByR` asks of every candidate change on `main`, for every witness path, whether
that candidate had read the path -- and `rereadBQ` answers by scanning the candidate's
reads, then, for a path naming a file that no longer exists, scanning them again while
deriving `liveKeyQ`/`keyPathQ` of each. A landing's reads are its build graph, hundreds
of paths. Traced on the clone frozen at 1421 (1,421 changes, 225 flagged landings),
that was 157,187 entries into `List.all` and **204.6 s of a 226.8 s** mapped refresh.

`Hot/ItemsC` already holds the answer the loaded `conflicts` uses: `RS` is a change's
reads as a hash set beside the set of paths its live read keys name, `rsOf` builds both
once, and `resolvedByY` asks with two lookups instead of two scans. Its equality
(`resolvedByY_eq`) holds for any `reach`, and `landingItemOnX_eq` carries it to a whole
row, so this is `readItemsFastT` with `SR` and `main`'s set built once per request and
handed to every row. The `csimp` moves here, to the last link, so the compiled
`readItems` -- the mapped refresh, conflicts and status -- reaches it; `readItemsFastT`
and its theorem stay as they landed in 1526. -/
def readItemsFastR (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let S := readStore R
  let src := readSource R S
  let M := R.main.toList
  let fo := Repo.files src
  let es := depPairs S
  let reach := reachA (adjOf es) (S.length + 1) es
  let cf := conflictFilesFast src ++ conflictFilesLenientFast src
  let dr := readDropped src
  let SW := S.map fun c' => (c', wsOf c')
  let SR := S.map fun r => (r, rsOf src fo r)
  let Mmain := Std.HashSet.ofList M
  let tc := treeConflicts src.tree
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnX src fo cf dr S SW SR Mmain M reach tc i fs)

/-- **The same items, for any reader and any rows.** -/
theorem readItemsFastR_eq (R : Rd) (rows : List (ChangeId × List Flag)) :
    readItemsFastR R rows = readItemsFastT R rows := by
  unfold readItemsFastR readItemsFastT
  simp only [landingItemOnX_eq]

@[csimp] theorem readItemsFast_eq_R : @readItemsFast = @readItemsFastR := by
  funext R rows
  exact ((readItemsFastR_eq R rows).trans (readItemsFastT_eq R rows)).symm

#print axioms readItemsFastR_eq
#print axioms readItemsFast_eq_R

theorem readItemsFast_eq (R : Rd) (rows : List (ChangeId × List Flag)) :
    readItemsFast R rows = readItems R rows := by
  unfold readItemsFast readItems
  simp only [conflictFilesFast_eq, conflictFilesLenientFast_eq]

@[csimp] theorem readItems_eq_fast : @readItems = @readItemsFast := by
  funext R rows
  exact (readItemsFast_eq R rows).symm


def openItems (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) : List String :=
  match readItems R rows with
  | .ok its => (its.filter fun it => it.isOpen && it.id.startsWith "L" &&
      (match it.json with
       | .obj fs => match fs.lookup "workspace" with
         | some (.str x) => x == w
         | _ => false
       | _ => false)).map (·.id)
  | .error _ => []

theorem openItems_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv)
    (rows : List (ChangeId × List Flag)) (w : String) :
    openItems R rows w = openOfI (itemsC rows) s w := by
  rw [openItems, readItems_eq hR I]
  rfl



def hint (w : String) (it : Item) : Bool := it.isOpen && it.id.startsWith "L" &&
  (match it.json with
   | .obj fs => match fs.lookup "workspace" with
     | some (.str x) => x == w
     | _ => false
   | _ => false)

theorem hint_file (w : String) (f : Nat) (p : List String) : hint w (fileItem f p) = false := by
  simp [hint, fileItem, List.lookup]

theorem hint_tree (w : String) (src : Repo.Src) (f : Nat) : hint w (treeItem src f) = false := by
  simp [hint, treeItem, List.lookup]

theorem hint_dropped (w : String) (src : Repo.Src) (f : Nat) (cs : List ChangeId) :
    hint w (droppedItem src f cs) = false := by
  simp [hint, droppedItem, List.lookup]

theorem openItems_nil (R : Rd) (w : String) : openItems R [] w = [] := by
  change (match readItems R [] with
    | .ok its => (its.filter (hint w)).map (·.id)
    | .error _ => []) = []
  have filterFalse {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
    induction xs <;> simp_all
  unfold readItems
  simp only [List.filterMap_nil, List.append_nil, List.filter_append, List.filter_map,
    Function.comp_def, hint_file, hint_tree, hint_dropped, filterFalse, List.map_nil,
    List.nil_append]

def openItemsFast (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) : List String :=
  if rows.isEmpty then [] else openItems R rows w

theorem openItemsFast_eq (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) :
    openItemsFast R rows w = openItems R rows w := by
  cases rows with
  | nil => exact (openItems_nil R w).symm
  | cons _ _ => rfl


@[csimp] theorem openItems_eq_fast : @openItems = @openItemsFast := by
  funext R rows w
  exact (openItemsFast_eq R rows w).symm


/-! ## Only this workspace's rows (C27-R-mapped-refresh)

A refresh ends its reply with the open items of the workspace it refreshed, and
`openItems` builds **every** item of **every** flagged row to keep the few that
name that workspace. On a production clone (1,745 rows, 273 items) that is
40-47 s, timed against the mapped daemon's own tables and its own reader -- the
single largest term of a mapped refresh once the line-id tables serve the views,
larger than every view term put together.

It need not be. A flagged landing's item carries the workspace that landed it
(`landingItemOnQ`'s `("workspace", .str c.info.agent)`), so a row whose change
belongs to some other workspace cannot produce an item this refresh prints:
`hint` already demands that field equal `w`. `ownRow` is that test, one lookup
in the store list, and `filter_own_filterMap` says filtering the rows first
changes nothing after `hint` -- for every row, every reader and every workspace.

The three item kinds that are not landings (`fileItem`, `treeItem`,
`droppedItem`) are unaffected: they are in both lists either way, and `hint`
drops them in both (`hint_file`, `hint_tree`, `hint_dropped`). `openItems [] w`
is already `[]` (`openItems_nil`), so a workspace with no flagged landing of its
own -- the ordinary case -- now reads no items at all. -/

/-- Can this row's landing name `w`? -/
def ownRow (S : List (Change Mochi.Impl.R)) (w : String) (r : ChangeId × List Flag) : Bool :=
  (S.find? (·.id == r.1)).any fun c => c.info.agent == w

/-- A landing item of another workspace is never a hint of this one. -/
theorem hint_landing (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change Mochi.Impl.R)) (M : List ChangeId) (reach : ChangeId → ChangeId → Bool)
    (w : String) (i : ChangeId) (fs : List Flag) (it : Item)
    (hf : landingItemOnQ src fo cf dr S M reach i fs = some it)
    (hw : ownRow S w (i, fs) = false) : hint w it = false := by
  unfold landingItemOnQ at hf
  cases hc : S.find? (fun c => c.id == i) with
  | none => rw [hc] at hf; cases hf
  | some c =>
    rw [hc] at hf
    simp only [ownRow, hc, Option.any_some] at hw
    simp only [bind, Option.bind, pure, Option.some.injEq] at hf
    subst hf
    simp [hint, List.lookup, hw]

/-- **Filtering the rows first changes nothing after `hint`.** -/
theorem filter_own_filterMap (S : List (Change Mochi.Impl.R)) (w : String)
    (g : (ChangeId × List Flag) → Option Item)
    (hg : ∀ r it, g r = some it → ownRow S w r = false → hint w it = false) :
    ∀ rows : List (ChangeId × List Flag),
    ((rows.filter (ownRow S w)).filterMap g).filter (hint w) = (rows.filterMap g).filter (hint w) := by
  intro rows
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filter_cons, List.filterMap_cons]
    cases ho : ownRow S w r with
    | true =>
      simp only [ite_true, List.filterMap_cons]
      cases hg' : g r with
      | none => exact ih
      | some it => rw [List.filter_cons, List.filter_cons, ih]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hg' : g r with
      | none => exact ih
      | some it =>
        rw [List.filter_cons, hg r it hg' ho]
        simpa using ih

theorem openItemsHint (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) :
    openItems R rows w = (match readItems R rows with
      | .ok its => (its.filter (hint w)).map (·.id)
      | .error _ => []) := rfl

/-- `openItemsFast`, reading the items of this workspace's rows only. -/
def openItemsOwn (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) : List String :=
  if rows.isEmpty then [] else openItems R (rows.filter (ownRow (readStore R) w)) w

/-- **The same hints, for any reader, any rows and any workspace.** -/
theorem openItemsOwn_eq (R : Rd) (rows : List (ChangeId × List Flag)) (w : String) :
    openItemsOwn R rows w = openItemsFast R rows w := by
  unfold openItemsOwn openItemsFast
  cases hr : rows.isEmpty with
  | true => simp only [ite_true]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [openItemsHint, openItemsHint]
    unfold readItems
    dsimp only
    simp only [List.filter_append]
    rw [filter_own_filterMap (readStore R) w _
      (fun r it h ho => by
        obtain ⟨i, fs⟩ := r
        exact hint_landing _ _ _ _ _ _ _ w i fs it h ho) rows]

@[csimp] theorem openItemsFast_eq_own : @openItemsFast = @openItemsOwn := by
  funext R rows w
  exact (openItemsOwn_eq R rows w).symm

#print axioms hint_landing
#print axioms filter_own_filterMap
#print axioms openItemsOwn_eq
#print axioms openItemsFast_eq_own

def agentC (R : Rd) (i : ChangeId) : String := ((R.obj i).map (·.info.agent)).getD ""

theorem agentC_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv) (i : ChangeId) :
    agentC R i = agentOfC s i := by
  rw [agentC, agentOfC, ReportRd.change_lookup I, hR.obj]
  cases s.changes[i]? <;> rfl

def labelC (R : Rd) (i : ChangeId) : String :=
  match R.obj i with
  | some c => s!"change {i} (by {c.info.agent}{if c.info.intent.isEmpty then "" else ": " ++ c.info.intent})"
  | none => s!"change {i}"

theorem labelC_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv) (i : ChangeId) :
    labelC R i = changeLabelC s i := by
  rw [labelC, changeLabelC, ReportRd.change_lookup I, hR.obj]
  cases s.changes[i]? <;> rfl

def based (R : Rd) (n : ChangeId) (ws : String) : List (List String) :=
  ((R.obj n).map fun c0 =>
    if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath (ReplyRd.src R [])) else []).getD []

theorem based_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv) (n : ChangeId) (ws : String) :
    based R n ws = ((changeOf s n).map fun c0 =>
      if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath (LogF.srcH s)) else []).getD [] := by
  rw [based, src_head hR, ReportRd.change_lookup I, hR.obj]
  cases s.changes[n]? <;> rfl

theorem reportHunks_head {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv)
    (c : Change Mochi.Impl.R) (r : Report) :
    ReplyRd.reportHunksW R (ReplyRd.src R []) c r = reportHunks s (LogF.srcH s) c r := by
  rw [ReplyRd.src_eq hR, ReplyRd.reportHunksW_src_eq hR I]
  rfl

/-- The original post-report continuation, factored without changing it. -/
def stateResult (rows : List (ChangeId × List Flag)) (inp : Input) (json : Bool) (ws : String)
    (st st2 : FState) (n h : ChangeId) (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let dir := wsDir ws
  if !r.conflicts.isEmpty then
    let src2 := LogF.srcH st2
    let (_, sds) := reportHunks st2 src2 c r
    let cs := r.conflicts.map (showKey src2)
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
  let W0 := Agent.viewFilesAny st2 st2.headView
  let hconf := (conflictFilesH st2 ++ conflictFilesLenientH st2).map (·.2) ++ ((treeConflicts (LogF.srcH st2).tree).eraseDups.filterMap
    fun f => lastPathOf (LogF.srcH st2) f)
  let oldV := st.changeView n
  let newV := st.changeView h
  -- the workspace's own bytes at a path this view does not have (`keptEdits`)
  let lost := recreated ((st.changeView n).get treePath).treeOps.toList
    ((st2.headView).get treePath).treeOps.toList
  let W1 := dropView W0 inp.files (fun p => (fileAt oldV p).map joinLines) lost
  let kept := keptEdits inp.files (fun p => (fileAt oldV p).map joinLines) W1
  let W := W1 ++ kept
  let keptP := kept.map (·.1)
  let moved := (parseReads inp.reads).filter fun p => fileAt oldV p != fileAt newV p
  if !moved.isEmpty then
    failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
  else
  let src := LogF.srcH st
  let based := ((changeOf st n).map fun c0 =>
    if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath src) else []).getD []
  let ch := Agent.changedPaths oldV newV
  let shown := ch.filter (· ∈ based)
  let others := ch.filter (· ∉ based)
  let hs := shown.map fun p => (p, Report.hunks ((fileAt oldV p).getD []) ((fileAt newV p).getD []))
  let opn := openOfI (itemsC rows) st (wsId ws)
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

/-- Reuse each view's lazy path/content index across the loop. -/
def stateResultM (rows : List (ChangeId × List Flag)) (inp : Input) (json : Bool) (ws : String)
    (st st2 : FState) (n h : ChangeId) (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let nc := Agent.fileCache (st.changeView n)
  let hc := Agent.fileCache (st.changeView h)
  let dir := wsDir ws
  if !r.conflicts.isEmpty then
    let src2 := LogF.srcH st2
    let (_, sds) := reportHunks st2 src2 c r
    let cs := r.conflicts.map (showKey src2)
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
  let W0 := Agent.viewFilesAny st2 st2.headView
  let hconf := (conflictFilesH st2 ++ conflictFilesLenientH st2).map (·.2) ++ ((treeConflicts (LogF.srcH st2).tree).eraseDups.filterMap
    fun f => lastPathOf (LogF.srcH st2) f)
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
  let based := ((changeOf st n).map fun c0 =>
    if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath src) else []).getD []
  let ch := Agent.changedCaches nc hc
  let shown := ch.filter (· ∈ based)
  let others := ch.filter (· ∉ based)
  let hs := shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))
  let opn := openOfI (itemsC rows) st (wsId ws)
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

@[csimp] theorem stateResult_eq_M : @stateResult = @stateResultM := by
  funext rows inp json ws st st2 n h c r
  unfold stateResultM
  simp only [Agent.fileCache_lookup, Agent.changedCaches_eq] <;> rfl


/-- Refresh's post-report continuation over reads, without retaining a global
line environment or converting the unchanged workspace to byte lists. -/
def readResult (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h : ChangeId)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let dir := wsDir ws
  if !r.conflicts.isEmpty then
    let src2 := ReplyRd.src A []
    let (_, sds) := ReplyRd.reportHunksW A src2 c r
    let cs := r.conflicts.map (showKey src2)
    (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
        ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
        ("conflicts", .arr (cs.map .str)),
        ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
          ("workspace", .str (agentC A i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
     else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
      sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {labelC A i}'s side\n{d}\n") ++
    [.exit exitFlagged]
  else
  -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
  -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
  let W0 := viewFilesAnyB A none
  let hconf := (conflictFilesRead A ++ conflictFilesLenientRead A).map (·.2) ++ ((treeConflicts (ReplyRd.src A []).tree).eraseDups.filterMap
    fun f => lastPathOf (ReplyRd.src A []) f)
  let oldV := ReplyRd.view R (some n)
  let newV := ReplyRd.view R (some h)
  -- the workspace's own bytes at a path this view does not have (`keptEdits`)
  let lost := recreated (baseGetRd R (some n) treePath).treeOps.toList
    (baseGetRd A none treePath).treeOps.toList
  let W1 := dropViewB W0 files (fun p => (ReplyRd.fileAt oldV p).map joinLines) lost
  let kept := keptEditsB files (fun p => (ReplyRd.fileAt oldV p).map joinLines) W1
  let W := W1 ++ kept
  let keptP := kept.map (·.1)
  let moved := (parseReads inp.reads).filter fun p => ReplyRd.fileAt oldV p != ReplyRd.fileAt newV p
  if !moved.isEmpty then
    failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
  else
  let src := ReplyRd.src R []
  let based := based R n ws
  let ch := changedIndexed oldV newV
  let shown := ch.filter (· ∈ based)
  let others := ch.filter (· ∉ based)
  let hs := shown.map fun p => (p, Report.hunks ((ReplyRd.fileAt oldV p).getD []) ((ReplyRd.fileAt newV p).getD []))
  let opn := openItems R rows (wsId ws)
  syncActsB dir files W ++
  refreshMark dir ((baseGetRd R (some h)) treePath).treeOps.toList (Base.change h) ++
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

/-- Reuse each view's lazy path/content index across the loop. -/
def readResultM (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h : ChangeId)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let nc := ReplyRd.lazyCache (Thunk.mk fun _ => ReplyRd.view R (some n))
  let hc := ReplyRd.lazyCache (Thunk.mk fun _ => ReplyRd.view R (some h))
  let dir := wsDir ws
  if !r.conflicts.isEmpty then
    let src2 := ReplyRd.src A []
    let (_, sds) := ReplyRd.reportHunksW A src2 c r
    let cs := r.conflicts.map (showKey src2)
    (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
        ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
        ("conflicts", .arr (cs.map .str)),
        ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
          ("workspace", .str (agentC A i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
     else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
      sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {labelC A i}'s side\n{d}\n") ++
    [.exit exitFlagged]
  else
  -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
  -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
  let W0 := viewFilesAnyB A none
  let hconf := (conflictFilesRead A ++ conflictFilesLenientRead A).map (·.2) ++ ((treeConflicts (ReplyRd.src A []).tree).eraseDups.filterMap
    fun f => lastPathOf (ReplyRd.src A []) f)
  -- the workspace's own bytes at a path this view does not have (`keptEdits`)
  let lost := recreated (baseGetRd R (some n) treePath).treeOps.toList
    (baseGetRd A none treePath).treeOps.toList
  let W1 := dropViewB W0 files (fun p => (nc.lookup p).map joinLines) lost
  let kept := keptEditsB files (fun p => (nc.lookup p).map joinLines) W1
  let W := W1 ++ kept
  let keptP := kept.map (·.1)
  let moved := (parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p
  if !moved.isEmpty then
    failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
  else
  let src := ReplyRd.src R []
  let based := based R n ws
  let ch := Agent.changedCaches nc hc
  let shown := ch.filter (· ∈ based)
  let others := ch.filter (· ∉ based)
  let hs := shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))
  let opn := openItems R rows (wsId ws)
  syncActsB dir files W ++
  refreshMark dir ((baseGetRd R (some h)) treePath).treeOps.toList (Base.change h) ++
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

@[csimp] theorem readResult_eq_M : @readResult = @readResultM := by
  funext rows inp files json ws R A n h c r
  unfold readResultM readResult
  simp only [ReplyRd.lazyCache_lookup, changedLazyCaches_eq, Thunk.get, changedIndexed_eq] <;> rfl


theorem readResult_eq {R A : Rd} {st st2 : FState} (hR : R.Agrees st) (I : st.Inv)
    (hA : A.Agrees st2) (I2 : st2.Inv) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (hfiles : files.toW = inp.files)
    (json : Bool) (ws : String) (n h : ChangeId) (c : Change Mochi.Impl.R) (r : Report) :
    readResult rows inp files json ws R A n h c r = stateResult rows inp json ws st st2 n h c r := by
  have ha : agentC A = agentOfC st2 := funext (agentC_eq hA I2)
  have hl : labelC A = changeLabelC st2 := funext (labelC_eq hA I2)
  unfold readResult stateResult
  simp only [conflictFilesRead_eq, conflictFilesLenientRead_eq]
  simp only [reportHunks_head hA I2]
  simp only [src_head hA, ha, hl, conflicts_head hA I2,
    conflicts_lenient_head hA I2, syncActsB_eq, toW_append, keptEditsB_eq, dropViewB_eq,
    baseGetRd_eq hR I, baseGetRd_eq hA I2,
    keptEditsB_fst, viewFilesAnyB_eq hA I2, hfiles,
    ReplyRd.view_eq hR I, ReplyRd.fileAt_ofView, based_eq hR I, changedIndexed_eq,
    changedPaths_ofView, openItems_eq hR I, src_head hR]

#print axioms readItemsFastT_eq
#print axioms readItemsFast_eq_T

end Mochi.Foot.RefreshRd
