import Mochi.Hot.PlanT
import Mochi.Hot.Reply
import Mochi.Hot.ReplyH

/-!
# C27-M (c): the conflicts list on the thin store, with the dropped edits once

With the flagged landings from the table (`itemsT`), `mochi conflicts` on a
copy of production's store still took 95 s and grew `mochid` by 6 GB: the
source was built on the whole store with every op's past (+5.7 GB), and
`dropped` (7 s) was computed again for each flagged landing (`landingItemOn`).
`itemsC` builds the source on the thin store (`storeOfT`: no op's past, 18 ms),
computes the dropped edits once, by `droppedH` (0.75 s; `droppedH_eq`), and
passes them to each landing (`landingItemOnD`). Every part of the list reads
only what thinning keeps (`landingItemOn_thin`, `droppedItem_thin`, and the
existing `dropped_thin`, `staleJ_thin`, `changeLabel_thin'`), so it is the same
list (`itemsC_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Thin

/-! ## Invariance under thinning -/

theorem find_thin (S : List (Change R)) (i : ChangeId) :
    (S.map thin).find? (·.id == i) = (S.find? (·.id == i)).map thin := by
  rw [List.find?_map]; rfl

theorem rereadB_thin (src : Repo.Src) : rereadB (thinSrc src) = rereadB src := rfl

theorem resolvedBy_thin (src : Repo.Src) (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (wit : List (ChangeId × List Path)) :
    resolvedBy (thinSrc src) (S.map thin) M (thin c) wit = resolvedBy src S M c wit := by
  unfold resolvedBy
  rw [depPairs_thin, rereadB_thin, List.filter_map, List.map_map]
  rfl

theorem insertedLines_thin (src : Repo.Src) (i : ChangeId) (f : Nat) :
    insertedLines (thinSrc src) i f = insertedLines src i f := by
  unfold insertedLines
  rw [show (thinSrc src).store = src.store.map thin from rfl, find_thin]
  cases src.store.find? (·.id == i) with
  | none => rfl
  | some c =>
    simp only [Option.map_some, lopsAt_thin, List.filter_map]
    rw [← List.map_take, List.filterMap_map]
    rfl

theorem droppedItem_thin (src : Repo.Src) (f : Nat) (cs : List ChangeId) :
    droppedItem (thinSrc src) f cs = droppedItem src f cs := by
  unfold droppedItem
  simp only [pathOrInode_thin, insertedLines_thin]
  rw [show (thinSrc src).store = src.store.map thin from rfl, changeLabel_thin']
  simp only [agentOf_thin]

theorem treeItem_thin (src : Repo.Src) : treeItem (thinSrc src) = treeItem src := rfl

theorem conflictFilesOn_thin (src : Repo.Src) : conflictFilesOn (thinSrc src) = conflictFilesOn src := by
  unfold conflictFilesOn; rw [conflicts_thin]; rfl

theorem conflictFilesLenientOn_thin (src : Repo.Src) :
    conflictFilesLenientOn (thinSrc src) = conflictFilesLenientOn src := by
  unfold conflictFilesLenientOn; rw [files_thin, conflicts_thin]; rfl

theorem landingItemOn_thin (src : Repo.Src) (cf : List (Nat × List String)) (S : List (Change R))
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landingItemOn (thinSrc src) cf (S.map thin) M i fs = landingItemOn src cf S M i fs := by
  unfold landingItemOn
  rw [find_thin]
  cases S.find? (·.id == i) with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    rw [staleBy_thin, resolvedBy_thin, dropped_thin, writes_thin, staleJ_thin, changeLabel_thin']
    rfl

/-! ## The list -/

/-- `landingItemOn` with `main`'s dropped edits given (`landingItemOnD_eq`). -/
def landingItemOnD (src : Repo.Src) (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (S : List (Change R))
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleBy S (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then resolvedBy src S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty))
  let isOpen := staleOpen || confOpen
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJ src S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null)],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKey src))} unseen"⟩

theorem landingItemOnD_eq (src : Repo.Src) (cf : List (Nat × List String)) (S : List (Change R))
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landingItemOnD src cf (dropped src) S M i fs = landingItemOn src cf S M i fs := rfl

/-- `itemsWithT` with the dropped edits computed once, by `droppedH`. -/
def itemsWithC (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := droppedH src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    (treeConflicts src.tree).eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnD src cf dr S M i fs)

theorem itemsWithC_eq (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    itemsWithC rows st S = itemsWithT rows st S := by
  unfold itemsWithC itemsWithT
  simp only [droppedH_eq, landingItemOnD_eq]

theorem itemsWithT_thin (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    itemsWithT rows st (S.map thin) = itemsWithT rows st S := by
  unfold itemsWithT
  simp only [srcWith_thin, conflictFilesOn_thin, conflictFilesLenientOn_thin, thinSrc_tree, treeItem_thin,
    dropped_thin, droppedItem_thin, landingItemOn_thin]

/-- The conflicts list from the table, on the thin store, with the dropped edits once. -/
def itemsC (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  itemsWithC rows st (Forge.Thin.storeOfT st)

/-- **It is `itemsT`**, so (`itemsT_eq`) `items` whenever `rows` is the table. -/
theorem itemsC_eq (rows : List (ChangeId × List Flag)) (st : FState) : itemsC rows st = itemsT rows st := by
  unfold itemsC itemsT
  rw [itemsWithC_eq, storeOfT_storeOf, itemsWithT_thin]

end Mochi.Impl.Agent
