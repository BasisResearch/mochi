import Mochi.Foot.ReplyRead
import Mochi.Foot.KeyRead
import Mochi.Hot.ItemsC
import Mochi.Forge.SiteFl
import Mochi.Remote.ResolveSides
import Mochi.Foot.RunColumns
import Mochi.Foot.ClientPlan
import Mochi.Foot.ReaderIxFuse

/-! Conflicts from the pinned reader and its kept flag rows. No `FState`
is constructed and no landing-engine replay is performed. -/
namespace Mochi.Foot.ConflictsRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

/-- Local conflicts need the head of every file. Use the daemon's compact
reader rather than forcing the one-shot reader's cold snapshot tables. -/
def preparedReader (D : Mochi.Disk.RdTables) : Rd :=
  (preparedRunData D none).store.reads

def preparedReaderFused (D : Mochi.Disk.RdTables) : Rd :=
  let get := Mochi.Disk.changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let deps := depIndex get tabs.op.order
  (preparedRunDataWith D none tabs.op tabs.anc deps tabs.keyCache tabs.cols).store.reads

theorem preparedReaderFused_eq (D : Mochi.Disk.RdTables) :
    preparedReaderFused D = preparedReader D := by
  dsimp only [preparedReaderFused, preparedReader]
  rw [preparedRunDataWith_eq D none
    (fuseTabs_op _ _ D.small.nextId) (fuseTabs_anc _ _ D.small.nextId) rfl
    (fuseTabs_keys _ _ D.small.nextId) (fuseTabs_cols _ _ D.small.nextId)]

theorem preparedReader_eq {D : Mochi.Disk.RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb) :
    preparedReader D = (clientStore D).reads := by
  unfold preparedReader
  rw [preparedRunData_eq]
  change (preparedCompact D none).reads = _
  rw [preparedCompact_eq hl I hD, preparedStoreText_eq, preparedStoreCached_eq,
    preparedStore_eq hl I hD (by trivial)]
  exact (rdDiskLazy_eq D).symm

def source (R : Rd) (S : List (Change Mochi.Impl.R)) : Repo.Src :=
  ReplyRd.src R S

theorem source_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (S : List (Change Mochi.Impl.R)) : source R S = srcWith st S := by
  exact ReplyRd.src_eq h S

/-- Test live membership before asking for a file graph. Most operation IDs
are not live file inodes; querying their mapped head scans main needlessly.
`rangeFilter` retains the original numeric order without allocating a range. -/
def inodeBound (S : List (Change Mochi.Impl.R)) : Nat :=
  S.foldl (fun m c => c.edits.foldl (fun n e => (BuiltBase.editIds e).foldl max n) m) 0 + 1

theorem inodeBound_eq (S : List (Change Mochi.Impl.R)) :
    inodeBound S = BuiltBase.nidOf S := by
  simp only [inodeBound, BuiltBase.nidOf, List.foldl_flatMap]

def conflictsFrom (src : Repo.Src) (fo : Option (List (Nat × List String))) : List Nat :=
  match fo with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    BlameF.rangeFilter (fun f => live.contains f && (src.doc f).isNone)
      (inodeBound src.store) []
  | none => BlameF.rangeFilter (fun f => (src.doc f).isNone) (inodeBound src.store) []

theorem conflictsFrom_eq (src : Repo.Src) :
    conflictsFrom src (Repo.files src) = Repo.conflicts src := by
  unfold conflictsFrom Repo.conflicts Repo.conflictedInodes
  rw [inodeBound_eq]
  cases Repo.files src with
  | none => simp only [BlameF.rangeFilter_eq, List.append_nil]
  | some fs =>
    simp only [BlameF.rangeFilter_eq, List.append_nil, List.filter_filter]
    apply List.filter_congr
    intro f _
    rw [LogF.contains_ofList_iff]
    have he : (fs.any fun x => x.1 == f) = decide (f ∈ fs.map (·.1)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true, List.mem_map]
      simp only [beq_iff_eq]
    rw [he, Bool.and_comm]

/-- The existing optimized item renderer, with its two state projections
(`mainOf` and `srcWith`) answered directly by the mapped reader. -/
def items (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let S := ReplyRd.store R
  let M := R.main.toList
  let src := source R S
  let fo := Repo.files src
  let cs := conflictsFrom src fo
  let cf := conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
  let dr := droppedHW src
  let tc := treeConflicts src.tree
  let common := cf.map (fun (f, p) => fileItem f p) ++
    tc.eraseDups.map (treeItem src) ++ dr.map (fun (f, cs) => droppedItem src f cs)
  match rows with
  | [] => .ok common
  | _ :: _ =>
    let es := depPairs S
    let descending := descendingEdges es
    let adj := adjOf es
    let reach := checkedReach es adj (S.length + 1) descending
    let anc := ancOf adj (S.length + 1)
    let SW := S.map fun c => (c, wsOf c)
    let SR := S.map fun c => (c, rsOf src fo c)
    let Mmain := Std.HashSet.ofList M
    .ok (common ++
      rows.filterMap fun (i, fs) =>
        landingItemOnZ src fo cf dr S SW SR Mmain M es descending anc reach tc i fs)

theorem items_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (rows : List (ChangeId × List Flag)) : items R rows = itemsC rows st := by
  have hy : items R rows = itemsWithY rows st (Thin.storeOfT st) := by
    cases rows <;>
    simp only [items, itemsWithY, ReplyRd.store_eq h, source_eq h I, h.main, mainOf, conflictsFrom_eq, List.filterMap_nil, List.append_nil]
  rw [hy, ← itemsWithV_eq_Y, ← itemsWithW_eq_V, itemsWithW_eq, itemsWithQ_eq]
  rfl

def acts (R : Rd) (rows : List (ChangeId × List Flag)) (json : Bool) : List Action :=
  match items R rows with
  | .error e => failA json e
  | .ok its =>
    let code := if its.any (·.isOpen) then exitOpen else exitOk
    (if json then
      [outJ (.obj [("ok", .bool true), ("items", .arr (its.map (·.json))),
        ("open", .arr ((its.filter (·.isOpen)).map fun it => .str it.id)), ("exit", .num code)])]
    else if its.isEmpty then [say "nothing to resolve\n"]
    else its.flatMap fun it => it.text.map fun t => say (t ++ "\n")) ++ [.exit code]

theorem acts_eq {R : Rd} {st : FState} {rows : List (ChangeId × List Flag)}
    (h : R.Agrees st) (I : st.Inv) (T : Agent.TabOK st rows) (json : Bool) :
    acts R rows json = conflictsActs json st := by
  unfold acts conflictsActs
  rw [items_eq h I, itemsC_eq, itemsT_eq T]
  rfl

/-- Preserve the existing refresh-before-resolve hint policy too. -/
def finish (json : Bool) (messages : List Action) : Mochi.Remote.Plan :=
  let p : Mochi.Remote.Plan := {batch := none, server := [], reply := .acts messages}
  if json then p else Mochi.Remote.ResolveSides.conflictsHint p

def plan (R : Rd) (rows : List (ChangeId × List Flag)) (json : Bool) : Mochi.Remote.Plan :=
  finish json (acts R rows json)

theorem plan_eq {R : Rd} {st : FState} {rows : List (ChangeId × List Flag)}
    (h : R.Agrees st) (I : st.Inv) (T : Agent.TabOK st rows) (json : Bool)
    (base : Bytes) (files : WorkspaceB) :
    plan R rows json = Mochi.Remote.ResolveSides.add (.conflicts json) base files
      (Thunk.pure (.ok st)) {batch := none, server := [], reply := .acts (conflictsActs json st)} := by
  simp only [plan, acts_eq h I T, finish, Mochi.Remote.ResolveSides.add]

theorem plan_batch (R : Rd) (rows : List (ChangeId × List Flag)) (json : Bool) :
    (plan R rows json).batch = none := by
  unfold plan finish
  split
  · rfl
  · exact Mochi.Remote.ResolveSides.conflictsHint_batch _

theorem plan_server (R : Rd) (rows : List (ChangeId × List Flag)) (json : Bool) :
    (plan R rows json).server = [] := by
  unfold plan finish
  split
  · rfl
  · exact Mochi.Remote.ResolveSides.conflictsHint_server _

/-- The same exact-prefix/count/nodup validation as the existing site reader.
An absent or stale table is a miss, never an invented empty conflicts list. -/
def rowsFor (log : Bytes) (R : Rd) (kept : Option String) :
    Option (List (ChangeId × List Flag)) :=
  match kept.bind Site.parseKeptS with
  | some (ll, lh, m, rows) =>
    if ll ≤ log.length && hash (log.take ll) == lh && m == R.main.size &&
        Site.nodupGo {} R.main.toList then some rows else none
  | none => none

theorem rowsFor_eq {R : Rd} {st : FState} (h : R.Agrees st) (log : Bytes) (kept : Option String) :
    rowsFor log R kept = Site.tabFor log st kept := by
  simp only [rowsFor, Site.tabFor, h.main, mainOf, Array.length_toList]
  rfl

/-- Validate before constructing either reader; only `main` is inspected. -/
def rowsForMain (log : Bytes) (main : Array ChangeId) (kept : Option String) :
    Option (List (ChangeId × List Flag)) :=
  match kept.bind Site.parseKeptS with
  | some (ll, lh, m, rows) =>
    if ll ≤ log.length && hash (log.take ll) == lh && m == main.size &&
        Site.nodupGo {} main.toList then some rows else none
  | none => none

theorem rowsForMain_eq (log : Bytes) (R : Rd) (kept : Option String) :
    rowsForMain log R.main kept = rowsFor log R kept := rfl

#print axioms source_eq
#print axioms conflictsFrom_eq
#print axioms inodeBound_eq
#print axioms preparedReader_eq
#print axioms preparedReaderFused_eq
#print axioms items_eq
#print axioms acts_eq
#print axioms plan_eq
#print axioms plan_batch
#print axioms plan_server
#print axioms rowsFor_eq
#print axioms rowsForMain_eq
end Mochi.Foot.ConflictsRd
