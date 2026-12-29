import Mochi.Hot.PlanT
import Mochi.Hot.Reply
import Mochi.Hot.ReplyH
import Mochi.Impl.Agent.ReachF
import Mochi.Hot.DroppedQ
import Mochi.Hot.DroppedW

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
    rw [openBy_congr _ _ _ _ _ (writes_thin c) rfl]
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
  let ob := openBy fs staleOpen cf dr (treeConflicts src.tree) c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJ src S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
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

/-!
# C27-R-slow-resolve: the conflicts list without a closure per pair

On a copy of production cut at 368 (27 flagged landings), `mochi conflicts` took
520 s and a `resolve` with no edits ran into the 600 s cap, both with the kept
table, at almost no memory. The profile: half the time in `reachB`'s closure
(rebuilt from scratch for each pair: `staleBy` asks it once per change on
`main`, `resolvedBy` once per candidate and per witness, for every flagged
landing), and most of the rest in flattening `main`'s tree, which
`Api.pathOf` does again for every key `rereadB` and `showKey` look at.

`itemsQ` asks the same questions with the live files computed once (`pathOfQ`)
and reachability by one search per start (`reachA`, `reachA_eq`); `resolvedBy`'s
first match is a `find?` (`List.head?_filter`). Same list: `itemsQ_eq`.
-/


open Mochi.Forge.Json

/-- `Api.pathOf` with `main`'s live files given (`pathOfQ_eq`). -/
def pathOfQ (fo : Option (List (Nat × List String))) (f : Nat) : Option (List String) :=
  fo.bind fun fs => fs.lookup f

theorem pathOfQ_eq (src : Repo.Src) (f : Nat) : pathOfQ (Repo.files src) f = Api.pathOf src f := rfl

def keyPathQ (src : Repo.Src) (fo : Option (List (Nat × List String))) : Path → Option (List String)
  | ["f", n] => match n.toNat? with
    | some f => match pathOfQ fo f with
      | some p => some p
      | none => lastPath src.tree (src.tree.length + 1) f
    | none => none
  | _ => none

def liveKeyQ (fo : Option (List (Nat × List String))) : Path → Bool
  | ["f", n] => match n.toNat? with
    | some f => (pathOfQ fo f).isSome
    | none => false
  | _ => false

def rereadBQ (src : Repo.Src) (fo : Option (List (Nat × List String))) (reads : List Path) (k : Path) : Bool :=
  decide (k ∈ reads) || (!liveKeyQ fo k && match keyPathQ src fo k with
    | some p => reads.any fun q => observedPath (keyPathQ src fo) q == some p
    | none => false)

def showKeyQ (src : Repo.Src) (fo : Option (List (Nat × List String))) : Path → String
  | [] => "(the directory tree)"
  | ["f", n] => match n.toNat? with
    | some f => match pathOfQ fo f with
      | some p => pathStr p
      | none => match lastPath src.tree (src.tree.length + 1) f with
        | some p => pathStr p
        | none => s!"(file {f})"
    | none => "/".intercalate ["f", n]
  | p => "/".intercalate p

theorem keyPathQ_eq (src : Repo.Src) : keyPathQ src (Repo.files src) = keyPath src := by
  funext k; unfold keyPathQ keyPath; rfl

theorem liveKeyQ_eq (src : Repo.Src) : liveKeyQ (Repo.files src) = liveKey src := by
  funext k; unfold liveKeyQ liveKey; rfl

theorem rereadBQ_eq (src : Repo.Src) : rereadBQ src (Repo.files src) = rereadB src := by
  funext r k; unfold rereadBQ rereadB; rw [keyPathQ_eq, liveKeyQ_eq]; cases keyPath src k <;> rfl

theorem showKeyQ_eq (src : Repo.Src) : showKeyQ src (Repo.files src) = showKey src := by
  funext k; unfold showKeyQ showKey; rfl

def staleJQ (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (wit : List (ChangeId × List Path)) : J :=
  .arr (wit.map fun (i, ps) => .obj [("change", .num i), ("workspace", .str (agentOf S i)),
    ("paths", .arr (ps.map fun p => .str (showKeyQ src fo p)))])

theorem staleJQ_eq (src : Repo.Src) : staleJQ src (Repo.files src) = staleJ src := by
  funext S wit; unfold staleJQ staleJ; rw [showKeyQ_eq]

/-- `staleBy` with what `c` reaches given (`staleByR_eq`). -/
def staleByR (S : List (Change R)) (M : List ChangeId) (c : Change R) (q : ChangeId → Bool) :
    List (ChangeId × List Path) :=
  (S.filter fun c' => decide (c'.id ∈ M)).filterMap fun c' =>
    if c'.id ≠ c.id ∧ q c'.id = false ∧ c.reads.filter (· ∈ c'.writes) ≠ [] then
      some (c'.id, c.reads.filter (· ∈ c'.writes))
    else none

theorem staleByR_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleByR S M c (reachB (depPairs S) c.id) = staleBy S M c := rfl

/-- `resolvedBy` with reachability given, stopping at the first match (`resolvedByR_eq`). -/
def resolvedByR (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (M : List ChangeId) (c : Change R) (wit : List (ChangeId × List Path))
    (reach : ChangeId → ChangeId → Bool) : Option ChangeId :=
  (S.find? fun r => decide (r.id ∈ M) &&
    (let q := reach r.id
     q c.id && wit.all fun (j, ps) => q j && ps.all (rereadBQ src fo r.reads))).map (·.id)

theorem resolvedByR_eq (src : Repo.Src) (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (wit : List (ChangeId × List Path)) :
    resolvedByR src (Repo.files src) S M c wit (reachB (depPairs S)) = resolvedBy src S M c wit := by
  unfold resolvedByR resolvedBy
  rw [rereadBQ_eq, List.head?_map, List.head?_filter]
  simp only [Bool.and_assoc]

def staleByRFiltered (S : List (Change R)) (M : List ChangeId) (c : Change R) (q : ChangeId → Bool) :
    List (ChangeId × List Path) :=
  let main := Std.HashSet.ofList M
  (S.filter fun d => main.contains d.id).filterMap fun d =>
    if c.reads.filter (· ∈ d.writes) ≠ [] ∧ d.id ≠ c.id ∧ q d.id = false then
      some (d.id, c.reads.filter (· ∈ d.writes))
    else none

theorem staleByRFiltered_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) (q : ChangeId → Bool) :
    staleByRFiltered S M c q = staleByR S M c q := by
  have hm (i : Nat) : (Std.HashSet.ofList M).contains i = decide (i ∈ M) := by
    rw [Std.HashSet.contains_ofList]
    exact Bool.eq_iff_iff.2 (by simp)
  simp only [staleByRFiltered, staleByR, hm, and_assoc, and_comm, and_left_comm]

@[csimp] theorem staleByR_eq_filtered : @staleByR = @staleByRFiltered := by
  funext S M c q
  exact (staleByRFiltered_eq S M c q).symm

def resolvedByRFiltered (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (M : List ChangeId) (c : Change R) (wit : List (ChangeId × List Path))
    (reach : ChangeId → ChangeId → Bool) : Option ChangeId :=
  let main := Std.HashSet.ofList M
  (S.find? fun r => main.contains r.id &&
    (wit.all fun (_, ps) => ps.all (rereadBQ src fo r.reads)) &&
    (let q := reach r.id
     q c.id && wit.all fun (j, _) => q j)).map (·.id)

theorem resolvedByRFiltered_eq (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (M : List ChangeId) (c : Change R) (wit : List (ChangeId × List Path))
    (reach : ChangeId → ChangeId → Bool) :
    resolvedByRFiltered src fo S M c wit reach = resolvedByR src fo S M c wit reach := by
  have hm (i : Nat) : (Std.HashSet.ofList M).contains i = decide (i ∈ M) := by
    rw [Std.HashSet.contains_ofList]
    exact Bool.eq_iff_iff.2 (by simp)
  simp only [resolvedByRFiltered, resolvedByR, hm]
  congr 2
  funext r
  have hand (p q : ChangeId × List Path → Bool) :
      (wit.all fun x => p x && q x) = (wit.all p && wit.all q) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, Bool.and_eq_true, forall_and]
  simp only [hand, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
@[csimp] theorem resolvedByR_eq_filtered : @resolvedByR = @resolvedByRFiltered := by
  funext src fo S M c wit reach
  exact (resolvedByRFiltered_eq src fo S M c wit reach).symm

/-! ## The resolver search, cheap test first (C27-S4-P0-mapped-refresh)

`resolvedByRFiltered` keeps `main` as a set, but it asks the **expensive**
question first: for every candidate `r` in the store it runs
`wit.all (ps.all (rereadBQ src fo r.reads))` -- one scan of `r`'s reads per
witness path -- and only then the reachability tests, which are two lookups.
Traced on a production clone frozen at 1421 (1,421 landings, 225 flagged), one
mapped `mochi refresh` entered that `List.all` **157,187 times for 204.6 s of a
226.8 s request**: 94% of it, and almost all of it on candidates the
reachability test would have rejected at once.

`resolvedByRCheap` asks them in the other order. The equality is the same
Boolean reasoning `resolvedByRFiltered_eq` already uses -- `List.all` splits
over a conjunction, and `&&` is commutative and associative -- so nothing about
what a resolver is changes, only when the dear question is asked. -/
def resolvedByRCheap (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (M : List ChangeId) (c : Change R) (wit : List (ChangeId × List Path))
    (reach : ChangeId → ChangeId → Bool) : Option ChangeId :=
  let main := Std.HashSet.ofList M
  (S.find? fun r => main.contains r.id &&
    (let q := reach r.id
     q c.id && (wit.all fun (j, _) => q j) &&
       (wit.all fun (_, ps) => ps.all (rereadBQ src fo r.reads)))).map (·.id)

/-- **The same resolver, for any store, witnesses and reachability.** -/
theorem resolvedByRCheap_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (S : List (Change R)) (M : List ChangeId) (c : Change R) (wit : List (ChangeId × List Path))
    (reach : ChangeId → ChangeId → Bool) :
    resolvedByRCheap src fo S M c wit reach = resolvedByRFiltered src fo S M c wit reach := by
  simp only [resolvedByRCheap, resolvedByRFiltered]
  congr 2
  funext r
  simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

@[csimp] theorem resolvedByRFiltered_eq_cheap : @resolvedByRFiltered = @resolvedByRCheap := by
  funext src fo S M c wit reach
  exact (resolvedByRCheap_eq src fo S M c wit reach).symm

/-- `landingItemOnD` with the live files and reachability given (`landingItemOnQ_eq`). -/
def landingItemOnQ (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List ChangeId)
    (reach : ChangeId → ChangeId → Bool) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleByR S (M.takeWhile (· != i)) c (reach c.id)
  let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf dr (treeConflicts src.tree) c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingItemOnQ_eq (src : Repo.Src) (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change R)) (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landingItemOnQ src (Repo.files src) cf dr S M (reachB (depPairs S)) i fs =
      landingItemOnD src cf dr S M i fs := by
  unfold landingItemOnQ landingItemOnD
  simp only [staleByR_eq, resolvedByR_eq, staleJQ_eq, showKeyQ_eq]

/-- `itemsWithC` with the live files once and one search per start. -/
def itemsWithQ (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let es := depPairs S
  let reach := reachA (adjOf es) (S.length + 1) es
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := droppedH src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    (treeConflicts src.tree).eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnQ src fo cf dr S M reach i fs)

theorem itemsWithQ_eq (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    itemsWithQ rows st S = itemsWithC rows st S := by
  have hR : reachA (adjOf (depPairs S)) (S.length + 1) (depPairs S) = reachB (depPairs S) :=
    funext (reachA_eq (depPairs S) (S.length + 1))
  unfold itemsWithQ itemsWithC
  simp only [hR, landingItemOnQ_eq]

/-- Reject impossible forward-ID searches only after checking every edge. -/
def descendingEdges (es : List (Nat × Nat)) : Bool := es.all fun e => decide (e.2 < e.1)

theorem descending_path {es : List (Nat × Nat)} (hd : descendingEdges es = true)
    {a b : Nat} (hp : Path' es a b) : b < a := by
  induction hp with
  | edge he =>
    have h := List.all_eq_true.1 hd _ he
    exact of_decide_eq_true h
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih2 ih1

theorem descending_not_reach {es : List (Nat × Nat)} (hd : descendingEdges es = true)
    (a b : Nat) (hab : a ≤ b) : reachB es a b = false := by
  apply Bool.eq_false_iff.2
  intro h
  have hh := descending_path hd ((reachB_iff es a b).1 h)
  omega

@[noinline] def checkedReach (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat))
    (n : Nat) (descending : Bool) (a b : Nat) : Bool :=
  if descending && decide (a ≤ b) then false else reachA adj n es a b

theorem checkedReach_eq (es : List (Nat × Nat)) (n a b : Nat) :
    checkedReach es (adjOf es) n (descendingEdges es) a b = reachB es a b := by
  unfold checkedReach
  split
  · next h =>
    have hh : descendingEdges es = true ∧ a ≤ b := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
    exact (descending_not_reach hh.1 a b hh.2).symm
  · exact congrFun (reachA_eq es n a) b

def itemsWithOrdered (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let es := depPairs S
  let descending := descendingEdges es
  let adj := adjOf es
  let reach := checkedReach es adj (S.length + 1) descending
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := droppedH src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    (treeConflicts src.tree).eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnQ src fo cf dr S M reach i fs)

theorem itemsWithOrdered_eq (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    itemsWithOrdered rows st S = itemsWithQ rows st S := by
  have he : checkedReach (depPairs S) (adjOf (depPairs S)) (S.length + 1) (descendingEdges (depPairs S)) =
      reachA (adjOf (depPairs S)) (S.length + 1) (depPairs S) := by
    funext a b
    rw [checkedReach_eq, reachA_eq]
  simp only [itemsWithOrdered, itemsWithQ, he]

@[csimp] theorem itemsWithQ_eq_ordered : @itemsWithQ = @itemsWithOrdered := by
  funext rows st S
  exact (itemsWithOrdered_eq rows st S).symm

/-- The conflicts list the daemon answers from (`itemsQ_eq`). -/
def itemsQ (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  itemsWithQ rows st (Forge.Thin.storeOfT st)

/-- **It is `itemsC`**, so `itemsT`, so `items` whenever `rows` is the table. -/
theorem itemsQ_eq (rows : List (ChangeId × List Flag)) (st : FState) : itemsQ rows st = itemsC rows st := by
  unfold itemsQ itemsC; rw [itemsWithQ_eq]

theorem itemsC_eq_itemsQ : @itemsC = @itemsQ := by
  funext rows st; exact (itemsQ_eq rows st).symm

/-!
# `mochi conflicts` with every change's write sets computed once (multilean, C27)

Measured by multilean on production (build 624, 627 changes): `conflicts` took 32 s
alone and 4-6 minutes beside other requests; on a copy, 135-160 s. The profile put
almost all of it in `staleByR`'s `c.reads.filter (· ∈ c'.writes)`, for every flagged
landing `c` and every earlier change `c'` on `main`: `Change.writes` is one path per
edit and is rebuilt on each call, a landing's reads are hundreds of paths (its build
graph), and membership is a list scan comparing paths string by string. A second cost
was `treeConflicts src.tree` (~150 ms on Mochi's tree ops), computed twice per flagged
landing.

`itemsWithW` asks the same questions with, per request, each change's writes as a hash
set and its distinct writes as a list (`WS`), each landing's reads as a hash set, the
prefix of `main` as a hash set, and the tree's conflicts computed once (`tc`). A pair is
looked at only when one of `c'`'s distinct writes is among `c`'s reads (a handful of
lookups); then the witness paths are `c.reads` filtered by the write set, the same list
in the same order. `droppedHW` (in `Hot/DroppedW.lean`) does the same for the dropped
edits.

Rebased onto head by gates: `itemsWithW` keeps 657's checked graph-order pruning
(`checkedReach`/`descendingEdges`, as `itemsWithOrdered` does), so neither
optimisation is lost. `staleByW_eq`, `landingItemOnW_eq` and `itemsWithW_eq` prove it
equal to `staleByR`, `landingItemOnQ` and `itemsWithQ`; `itemsW_eq` to `itemsQ`, so (by
`itemsQ_eq`) to `itemsC`, and to `items` whenever `rows` is the flags table.
-/

/-- A change's writes: as a set, and as a list of its distinct paths. -/
structure WS where
  set : Std.HashSet Path
  keys : List Path

def wsOf (c : Change R) : WS :=
  let s := Std.HashSet.ofList c.writes
  ⟨s, s.toList⟩

theorem wsOf_set (c : Change R) (p : Path) : (wsOf c).set.contains p = decide (p ∈ c.writes) := by
  simp [wsOf, Std.HashSet.contains_ofList]

theorem wsOf_keys (c : Change R) (p : Path) : p ∈ (wsOf c).keys ↔ p ∈ c.writes := by
  simp [wsOf, Std.HashSet.mem_toList, Std.HashSet.mem_ofList]

/-- `staleByR` with the write sets, the reads' set and `main`'s prefix as a set given. -/
def staleByW (SW : List (Change R × WS)) (Mset : Std.HashSet ChangeId) (c : Change R)
    (rset : Std.HashSet Path) (q : ChangeId → Bool) : List (ChangeId × List Path) :=
  (SW.filter fun (c', _) => Mset.contains c'.id).filterMap fun (c', w) =>
    if c'.id ≠ c.id ∧ q c'.id = false ∧ w.keys.any (rset.contains ·) then
      some (c'.id, c.reads.filter (w.set.contains ·))
    else none

theorem filter_ne_nil_iff (c c' : Change R) :
    c.reads.filter (· ∈ c'.writes) ≠ [] ↔ (wsOf c').keys.any ((Std.HashSet.ofList c.reads).contains ·) = true := by
  rw [List.any_eq_true]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
    rw [List.mem_filter] at hp
    refine ⟨p, (wsOf_keys c' p).mpr (of_decide_eq_true hp.2), ?_⟩
    simp [Std.HashSet.contains_ofList, hp.1]
  · rintro ⟨p, hw, hr⟩ h
    have hr' : p ∈ c.reads := by simpa [Std.HashSet.contains_ofList] using hr
    have : p ∈ c.reads.filter (· ∈ c'.writes) :=
      List.mem_filter.mpr ⟨hr', decide_eq_true ((wsOf_keys c' p).mp hw)⟩
    rw [h] at this; exact List.not_mem_nil this

theorem staleByW_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) (q : ChangeId → Bool) :
    staleByW (S.map fun c' => (c', wsOf c')) (Std.HashSet.ofList M) c (Std.HashSet.ofList c.reads) q =
      staleByR S M c q := by
  unfold staleByW staleByR
  rw [List.filter_map, List.filterMap_map]
  have hf : ((fun (x : Change R × WS) => (Std.HashSet.ofList M).contains x.1.id) ∘ fun c' => (c', wsOf c')) =
      fun c' => decide (c'.id ∈ M) := by
    funext c'; simp [Std.HashSet.contains_ofList]
  simp only [hf]
  congr 1
  funext c'
  simp only [Function.comp]
  have hset : (c.reads.filter fun p => (wsOf c').set.contains p) = c.reads.filter (· ∈ c'.writes) := by
    congr 1; funext p; rw [wsOf_set]
  by_cases h : c'.id ≠ c.id ∧ q c'.id = false ∧ c.reads.filter (· ∈ c'.writes) ≠ []
  · have h' : c'.id ≠ c.id ∧ q c'.id = false ∧ (wsOf c').keys.any ((Std.HashSet.ofList c.reads).contains ·) = true :=
      ⟨h.1, h.2.1, (filter_ne_nil_iff c c').mp h.2.2⟩
    rw [if_pos h', if_pos h, hset]
  · have h' : ¬ (c'.id ≠ c.id ∧ q c'.id = false ∧ (wsOf c').keys.any ((Std.HashSet.ofList c.reads).contains ·) = true) := by
      intro hh; exact h ⟨hh.1, hh.2.1, (filter_ne_nil_iff c c').mpr hh.2.2⟩
    rw [if_neg h', if_neg h]

/-- `landingItemOnQ` with the write sets and the tree's conflicts given (`landingItemOnW_eq`). -/
def landingItemOnW (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (SW : List (Change R × WS)) (M : List ChangeId)
    (reach : ChangeId → ChangeId → Bool) (tc : List Nat) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads) (reach c.id)
  let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf dr tc c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingItemOnW_eq (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List ChangeId)
    (reach : ChangeId → ChangeId → Bool) (i : ChangeId) (fs : List Flag) :
    landingItemOnW src fo cf dr S (S.map fun c' => (c', wsOf c')) M reach (treeConflicts src.tree) i fs =
      landingItemOnQ src fo cf dr S M reach i fs := by
  unfold landingItemOnW landingItemOnQ
  simp only [staleByW_eq]

/-- `itemsWithOrdered` with every change's writes as a set, once per request, and the
tree's conflicts computed once. Keeps 657's checked graph-order pruning. -/
def itemsWithW (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let es := depPairs S
  let descending := descendingEdges es
  let adj := adjOf es
  let reach := checkedReach es adj (S.length + 1) descending
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := droppedHW src
  let SW := S.map fun c' => (c', wsOf c')
  let tc := treeConflicts src.tree
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnW src fo cf dr S SW M reach tc i fs)

theorem itemsWithW_eq (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    itemsWithW rows st S = itemsWithQ rows st S := by
  have he : checkedReach (depPairs S) (adjOf (depPairs S)) (S.length + 1) (descendingEdges (depPairs S)) =
      reachA (adjOf (depPairs S)) (S.length + 1) (depPairs S) := by
    funext a b
    rw [checkedReach_eq, reachA_eq]
  simp only [itemsWithW, itemsWithQ, he, landingItemOnW_eq, ← droppedHQ_eq_W, ← droppedH_eq_Q]

/-! ## The flatten and the conflicted inodes, once per view (C27-R-itemscost)

`itemsWithW` already shares `main`'s live files as `fo`, but the conflicted
files are still found by `conflictFilesOn src ++ conflictFilesLenientOn src`,
and each of those recomputes what `fo` already holds: `conflictFilesOn` asks
`Api.pathOf src f` per conflicted inode, and `Api.pathOf` flattens `main`'s
tree every time, while `conflictFilesLenientOn` flattens it once more to decide
its first branch. On a copy of production (722 changes, 1,364 files) one
flatten is 810-957 ms and `Repo.conflicts src` is 2,658 ms, so a clean tree
pays the flatten three times over and a conflicted one pays `Repo.conflicts`
twice as well.

`conflictFilesV` and `conflictFilesLenientV` take the live files and the
conflicted inodes instead of a source, so `itemsWithV` computes each once.
Nothing else changes: `itemsWithW_eq_V` is unconditional and `@[csimp]`, so this
is what the compiler emits for `itemsWithW`, and `itemsC`/`itemsW`'s statements
and proofs are untouched.
-/

/-- `conflictFilesOn` with `main`'s live files and conflicted inodes given. -/
def conflictFilesV (fo : Option (List (Nat × List String))) (cs : List Nat) :
    List (Nat × List String) :=
  cs.filterMap fun f => (pathOfQ fo f).map (f, ·)

theorem conflictFilesV_eq (src : Repo.Src) :
    conflictFilesV (Repo.files src) (Repo.conflicts src) = conflictFilesOn src := by
  unfold conflictFilesV conflictFilesOn
  simp only [pathOfQ_eq]

/-- `conflictFilesLenientOn` with the same two given, and the tree it flattens. -/
def conflictFilesLenientV (fo : Option (List (Nat × List String))) (tree : List Tree.Op)
    (cs : List Nat) : List (Nat × List String) :=
  match fo with
  | some _ => []
  | none =>
    let t := lenientTree tree
    cs.filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f, ·)

theorem conflictFilesLenientV_eq (src : Repo.Src) :
    conflictFilesLenientV (Repo.files src) src.tree (Repo.conflicts src) =
      conflictFilesLenientOn src := rfl

/-- `itemsWithW` with the flatten and the conflicted inodes computed once. -/
def itemsWithV (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let cs := Repo.conflicts src
  let es := depPairs S
  let descending := descendingEdges es
  let adj := adjOf es
  let reach := checkedReach es adj (S.length + 1) descending
  let cf := conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
  let dr := droppedHW src
  let SW := S.map fun c' => (c', wsOf c')
  let tc := treeConflicts src.tree
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingItemOnW src fo cf dr S SW M reach tc i fs)

/-- **It is `itemsWithW`**, so `itemsC`'s and `itemsW`'s statements still hold. -/
@[csimp] theorem itemsWithW_eq_V : @itemsWithW = @itemsWithV := by
  funext rows st S
  simp only [itemsWithV, itemsWithW, conflictFilesV_eq, conflictFilesLenientV_eq]

/-! ## The reachability search, done once per row (C27-R-itemscost, step 2)

Step 1 hoisted the shared context, and that is not where the time goes. Timed
term by term on a production copy (664 changes, 664 on main, 1,223 files),
`Repo.files`, `Repo.conflicts`, `conflictFilesV`, `droppedHW` and
`treeConflicts` are each under a second, against 13.6 s for `itemsC rows st`.

What costs is the per-row pass, and almost all of it is one question:
`q c'.id`, asked for every change on main's prefix before the row. Timed inside
the closure, a row's queries over the prefix cost **3,816 ms** over 664 rows,
while walking the same prefix without asking costs **3 ms**.

`reachA` is built so that cannot happen: it runs `pastF`'s search once per
source and answers the rest from the set. `checkedReach` -- 657's guarded
wrapper -- takes the target as an explicit parameter, so
`checkedReach es adj n d a` is a closure that re-enters `reachA`, and therefore
re-runs the search, on **every** query. `staleByW` and `resolvedByR` both use it
that way (`let q := reach c.id`, then `q c'.id` per change on the prefix).

`ancOf` is that search as a value and `reachAt` is `checkedReach` with the
search already done, so a row computes it once: `anc c.id` is an *argument*, so
it is evaluated where the row binds it whatever the compiler does with arities.
Giving `checkedReach` `reachA`'s own shape instead -- match on `pastF`, then
return the closure -- does not work, and the reason is worth keeping: the
`descending && a ≤ b` guard answers a query with no search at all, and the two
call sites have opposite query shapes. `staleByW` asks `reach c.id c'.id` with
`c'.id < c.id`, so the guard never fires and the set is always wanted;
`resolvedByR` asks `reach r.id c.id` with `r.id < c.id` for most candidates, so
the guard fires and a search would be pure waste -- 664 of them per row. Forcing
the search ahead of the guard pays for the hotter loop to learn nothing and
measures worse than head. So only `staleByW`'s site is given the set, and
`resolvedByR` keeps the guard-first `checkedReach`.

Measured by alternating two binaries on the same production copy, three passes
each, taking each arm's minimum, with the host's load average recorded beside
every reading (it is shared with the rest of the fleet, and under load the
arms converge because both become dominated by contention):

| | `itemsC rows st`, 664 rows flagged both ways |
| --- | ---: |
| head (811) | **13,603 ms** (13,603 / 13,652 / 13,834) |
| this change | **9,935 ms** (9,935 / 10,454 / 10,623) |

The 3.7 s saved is the 3,816 ms of prefix queries above, which is the check that
the mechanism is the one claimed. The two binaries also agree at run time, not
only by `landingItemOnY_eq`: `itemsprof` digests every item's id and text and
both report n=3367.

Two things this item's history says to do were written, proved and measured, and
**neither pays**; they are not here, and the board item has the numbers.
Indexing the written paths so `staleByW` stops scanning the prefix's write keys
buys nothing because `WS.keys` dedups to about six paths per change (3,981
distinct writes over the whole store), so that scan was never the cost. Giving
`resolvedByR` each change's reads as a set and each flagged path's standing once
per row buys nothing either, measured against this same fixture. Attribution
came from building each variant and alternating it against head, after a
per-term breakdown gave three different wrong answers: Lean's `let` is strict,
so a term bound outside the clock has already been paid, and the compiler shares
a repeated expression with the `let` it came from, which makes a hoisted term
read 0 ms whether or not it is cheap.
-/

/-- `reachA`'s search as a value, so one row computes it once (`reachAt_eq`). -/
def ancOf (adj : Std.HashMap Nat (List Nat)) (n : Nat) (a : Nat) : Option (Std.HashSet Nat) :=
  pastF adj n a

/-- `checkedReach es adj n descending a` with that search already done. The
guard stays in front of it, so a guarded query still asks nothing. -/
def reachAt (es : List (Nat × Nat)) (descending : Bool) (a : Nat)
    (anc : Option (Std.HashSet Nat)) (b : Nat) : Bool :=
  if descending && decide (a ≤ b) then false else
    match anc with
    | some s => s.contains b
    | none => reachB es a b

theorem reachAt_eq (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat))
    (n : Nat) (descending : Bool) (a : Nat) :
    reachAt es descending a (ancOf adj n a) = checkedReach es adj n descending a := by
  funext b
  unfold reachAt ancOf checkedReach reachA
  cases pastF adj n a <;> rfl

theorem contains_ofList' {α} [BEq α] [Hashable α] [LawfulBEq α] (l : List α) (a : α) :
    (Std.HashSet.ofList l).contains a = decide (a ∈ l) := by
  rw [Std.HashSet.contains_ofList]
  exact Bool.eq_iff_iff.2 (by simp)

/-- A change's reads: as a set, and as the set of observed paths, including retired files. -/
structure RS where
  set : Std.HashSet Path
  live : Std.HashSet (List String)

/-- Both sets for one change, built once per view. -/
def rsOf (src : Repo.Src) (fo : Option (List (Nat × List String))) (r : Change R) : RS :=
  ⟨Std.HashSet.ofList r.reads,
   Std.HashSet.ofList (r.reads.filterMap (observedPath (keyPathQ src fo)))⟩

theorem contains_liveOf (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (reads : List Path) (p : List String) :
    (Std.HashSet.ofList
        (reads.filterMap fun q => if liveKeyQ fo q then keyPathQ src fo q else none)).contains p =
      reads.any fun q => liveKeyQ fo q && keyPathQ src fo q == some p := by
  rw [contains_ofList', Bool.eq_iff_iff]
  simp only [List.mem_filterMap, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨q, hq, hk⟩
    split at hk
    · exact ⟨q, hq, by assumption, hk⟩
    · exact absurd hk (by simp)
  · rintro ⟨q, hq, hl, hk⟩
    refine ⟨q, hq, ?_⟩
    split
    · exact hk
    · exact absurd hl (by assumption)

/-- A flagged path with its liveness and the file it names. `resolvedByR` asks
both for every candidate resolver; neither depends on the candidate. -/
def keyOf (src : Repo.Src) (fo : Option (List (Nat × List String))) (k : Path) :
    Path × Bool × Option (List String) :=
  (k, liveKeyQ fo k, keyPathQ src fo k)

/-- `rereadBQ` with the path's standing and the change's reads given. -/
def rereadBY (rs : RS) (x : Path × Bool × Option (List String)) : Bool :=
  rs.set.contains x.1 || (!x.2.1 && match x.2.2 with
    | some p => rs.live.contains p
    | none => false)

theorem rereadBY_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (r : Change R) (k : Path) :
    rereadBY (rsOf src fo r) (keyOf src fo k) = rereadBQ src fo r.reads k := by
  unfold rereadBY rereadBQ rsOf keyOf
  rw [contains_ofList']
  cases h : keyPathQ src fo k with
  | none => simp
  | some p =>
    rw [Bool.eq_iff_iff]
    simp [contains_ofList', List.any_eq_true, List.mem_filterMap]

/-- The same as functions, so it rewrites under `List.all`. -/
theorem rereadBY_eq' (src : Repo.Src) (fo : Option (List (Nat × List String))) (r : Change R) :
    (fun k => rereadBY (rsOf src fo r) (keyOf src fo k)) = rereadBQ src fo r.reads := by
  funext k; exact rereadBY_eq src fo r k

/-- The stale witnesses with each flagged path's standing computed once per row. -/
def witInfo (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (wit : List (ChangeId × List Path)) :
    List (ChangeId × List (Path × Bool × Option (List String))) :=
  wit.map fun (j, ps) => (j, ps.map (keyOf src fo))

/-- `resolvedByR` with every change's reads as sets and `main` as a set, both
built once per view, and each flagged path's standing given (`resolvedByY_eq`). -/
def resolvedByY (SR : List (Change R × RS)) (Mset : Std.HashSet ChangeId) (c : Change R)
    (witI : List (ChangeId × List (Path × Bool × Option (List String))))
    (reach : ChangeId → ChangeId → Bool) : Option ChangeId :=
  (SR.find? fun x => Mset.contains x.1.id &&
    (witI.all fun (_, ps) => ps.all (rereadBY x.2)) &&
    (let q := reach x.1.id
     q c.id && witI.all fun (j, _) => q j)).map (·.1.id)

theorem resolvedByY_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (wit : List (ChangeId × List Path)) (reach : ChangeId → ChangeId → Bool) :
    resolvedByY (S.map fun r => (r, rsOf src fo r)) (Std.HashSet.ofList M) c
        (witInfo src fo wit) reach = resolvedByR src fo S M c wit reach := by
  rw [← resolvedByRFiltered_eq]
  unfold resolvedByY resolvedByRFiltered witInfo
  rw [List.find?_map, Option.map_map]
  simp only [Function.comp_def, List.all_map, rereadBY_eq', contains_ofList']

/-- `landingItemOnW` with the row's reachability search given
(`landingItemOnY_eq`). -/
def landingItemOnY (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (SW : List (Change R × WS))
    (M : List ChangeId) (es : List (Nat × Nat)) (descending : Bool)
    (anc : ChangeId → Option (Std.HashSet Nat))
    (reach : ChangeId → ChangeId → Bool) (tc : List Nat) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads)
    (reachAt es descending c.id (anc c.id))
  let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf dr tc c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingItemOnY_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (S : List (Change R))
    (SW : List (Change R × WS)) (M : List ChangeId) (es : List (Nat × Nat))
    (adj : Std.HashMap Nat (List Nat)) (n : Nat) (descending : Bool)
    (tc : List Nat) (i : ChangeId) (fs : List Flag) :
    landingItemOnY src fo cf dr S SW M es descending (ancOf adj n)
        (checkedReach es adj n descending) tc i fs =
      landingItemOnW src fo cf dr S SW M (checkedReach es adj n descending) tc i fs := by
  unfold landingItemOnY landingItemOnW
  simp only [reachAt_eq]


/-- `landingItemOnY` with the resolver's reread question given as well: each
change's reads as sets once per view (`SR`), `main` as a set, and each flagged
path's standing once per row (`landingItemOnZ_eq`).

Kept as a layer of its own rather than extra parameters on `landingItemOnY`,
because that theorem landed in 858 and `tools/spec_statements.sh` refuses a
changed statement -- it refused exactly this edit when I first wrote it as a
signature change. -/
def landingItemOnZ (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (SW : List (Change R × WS))
    (SR : List (Change R × RS)) (Mmain : Std.HashSet ChangeId)
    (M : List ChangeId) (es : List (Nat × Nat)) (descending : Bool)
    (anc : ChangeId → Option (Std.HashSet Nat))
    (reach : ChangeId → ChangeId → Bool) (tc : List Nat) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads)
    (reachAt es descending c.id (anc c.id))
  let res := if Flag.stale ∈ fs then resolvedByY SR Mmain c (witInfo src fo wit) reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf dr tc c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingItemOnZ_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (S : List (Change R))
    (SW : List (Change R × WS)) (M : List ChangeId) (es : List (Nat × Nat))
    (adj : Std.HashMap Nat (List Nat)) (n : Nat) (descending : Bool)
    (tc : List Nat) (i : ChangeId) (fs : List Flag) :
    landingItemOnZ src fo cf dr S SW (S.map fun r => (r, rsOf src fo r)) (Std.HashSet.ofList M)
        M es descending (ancOf adj n) (checkedReach es adj n descending) tc i fs =
      landingItemOnW src fo cf dr S SW M (checkedReach es adj n descending) tc i fs := by
  unfold landingItemOnZ landingItemOnW
  simp only [reachAt_eq, resolvedByY_eq]

/-! ## The resolver's reread question by lookup, on any reach (C27-S4-P0-mapped-refresh)

`landingItemOnZ` above answers it with the read sets, but only for a row whose
reachability search comes as `ancOf`/`checkedReach`, which is how the loaded
`itemsWithY` runs. The mapped reader's refresh (`Foot/RefreshResult.readItemsFastT`)
carries its own `reachA` closure, so it cannot use that theorem and was still
calling `resolvedByR`: traced on the clone frozen at 1421, `rereadBQ`'s scans were
157,187 `List.all` entries and 204.6 s of a 226.8 s mapped refresh, the last large
cost in it after 1526 and 1565.

`landingItemOnX` is `landingItemOnW` with the resolver's question asked of the read
sets (`resolvedByY`, whose equality holds for **any** `reach`), and nothing else
changed. -/
def landingItemOnX (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (SW : List (Change R × WS))
    (SR : List (Change R × RS)) (Mmain : Std.HashSet ChangeId) (M : List ChangeId)
    (reach : ChangeId → ChangeId → Bool) (tc : List Nat) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads) (reach c.id)
  let res := if Flag.stale ∈ fs then resolvedByY SR Mmain c (witInfo src fo wit) reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf dr tc c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

/-- **The same item, for any reach and any row.** -/
theorem landingItemOnX_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (S : List (Change R))
    (SW : List (Change R × WS)) (M : List ChangeId) (reach : ChangeId → ChangeId → Bool)
    (tc : List Nat) (i : ChangeId) (fs : List Flag) :
    landingItemOnX src fo cf dr S SW (S.map fun r => (r, rsOf src fo r)) (Std.HashSet.ofList M)
        M reach tc i fs =
      landingItemOnW src fo cf dr S SW M reach tc i fs := by
  unfold landingItemOnX landingItemOnW
  simp only [resolvedByY_eq]

#print axioms landingItemOnX_eq

/-- `itemsWithV` with each row's reachability search done once. -/
def itemsWithY (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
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
  let SR := S.map fun r => (r, rsOf src fo r)
  let Mmain := Std.HashSet.ofList M
  let tc := treeConflicts src.tree
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) =>
      landingItemOnZ src fo cf dr S SW SR Mmain M es descending anc reach tc i fs)

/-- **It is `itemsWithV`**, so `itemsWithW`'s, `itemsC`'s and `itemsW`'s
statements still hold. -/
@[csimp] theorem itemsWithV_eq_Y : @itemsWithV = @itemsWithY := by
  funext rows st S
  simp only [itemsWithV, itemsWithY, landingItemOnZ_eq]

/-- The conflicts list, with the write sets (`itemsW_eq`). -/
def itemsW (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  itemsWithW rows st (Forge.Thin.storeOfT st)

/-- **It is `itemsQ`**, so `itemsC` (`itemsQ_eq`), so `items` whenever `rows` is the table. -/
theorem itemsW_eq (rows : List (ChangeId × List Flag)) (st : FState) : itemsW rows st = itemsQ rows st := by
  unfold itemsW itemsQ; rw [itemsWithW_eq]

/-- The compiled code runs `itemsC` as `itemsW` (the daemon's planners, refresh,
resolve and the retry check all take `itemsC`). -/
@[csimp] theorem itemsC_eq_itemsW : @itemsC = @itemsW := by
  funext rows st; rw [itemsW_eq, itemsQ_eq]

end Mochi.Impl.Agent
