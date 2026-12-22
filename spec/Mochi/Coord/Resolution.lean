import Mochi.Coord.Protocol
import Mochi.Coord.Reconcile
import Mochi.Foot.ConflictsDrops
import Mochi.Remote.LoadedFlags
import Mochi.Foot.RetryKeys
import Mochi.Remote.ReqB

/-! Reconcile closed ids using committed resolution events and the original
workspace's numbered changes. A retry can append an old event at the end of
the log, so event order is not a resolution clock. -/
namespace Mochi.Coord
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge.Json (J)
open Mochi.Foot Mochi.Remote
open Mochi.Impl.Agent.Workspaces (numF strF field)

structure Receipt where
  change : Nat
  ids : List String

def idsOf (e : J) (key : String) : List String :=
  match field e key with
  | some (.arr xs) => xs.filterMap fun | .str s => some s | _ => none
  | _ => []

private def eventsOfKind (events kind : String) : List J :=
  (events.splitOn "\n").filterMap fun line => do
    guard (line.contains ("\"event\":\"" ++ kind ++ "\""))
    let e ← Mochi.Forge.Json.parse line.toList
    guard (strF e "event" == some kind)
    return e

/-- An inode number alone is not evidence of a conflict. Bind each event
to a landed resolver with the same workspace, intent and ordered ids. -/
def receipts (R : Rd) (events : String) : List Receipt :=
  (eventsOfKind events "resolve").filterMap fun e => do
    let n ← numF e "change"
    guard (R.main.contains n)
    let c ← R.obj n
    let ids := idsOf e "ids"
    let suffix := "resolve " ++ " ".intercalate ids
    guard (c.info.intent == suffix || c.info.intent.endsWith ("; " ++ suffix))
    guard (strF e "workspace" == some c.info.agent)
    let doneIds := (idsOf e "resolved").filter fun id =>
      ids.contains id && !(idsOf e "open").contains id
    return ⟨n,doneIds⟩

def itemNumber (id : String) := (id.drop 1).toString.toNat?.getD 0

private def treeEdit (f : Nat) : CEdit → Bool
  | .tree i raw => (⟨i,raw,[]⟩ : Tree.Op).inode == f
  | _ => false

def touches (R : Rd) (n : Nat) (id : String) : Bool :=
  let f := itemNumber id
  id.startsWith "F" && ((R.writers (fileKey f)).contains n ||
    (R.obj n).any fun o => o.edits.any (treeEdit f) ||
      (R.main.contains (n+1) && (R.obj (n+1)).any fun m =>
        Reconcile.modeCompanion o m && m.edits.any (treeEdit f)))

private def latest (R : Rd) (changes : List Nat) : Option Nat :=
  R.main.toList.reverse.find? changes.contains

/-- Do not reuse evidence across successive conflicts of one inode. A
submitted change can land out of numerical order. -/
private def sameEpisode (R : Rd) (rs : List Receipt) (id : String) (n hi : Nat) : Bool :=
  let main := R.main.toList
  let a := main.idxOf n
  let b := main.idxOf hi
  a < b && !(rs.any fun r => r.ids.contains id &&
    a ≤ main.idxOf r.change && main.idxOf r.change < b)

def resolver (R : Rd) (items : List Item) (rs : List Receipt) (id : String) : Option Nat :=
  let direct := (rs.filter fun r => r.ids.contains id).map (·.change)
  if id.startsWith "F" then latest R direct else
  let i := itemNumber id
  let it := items.find? (·.id == id)
  let stale := it.bind fun x => numF x.json "resolved_by"
  -- An F-only resolution can also close an L. Require a conflicted landing
  -- in this episode, with an actual write and causal coverage by the resolver.
  let related := (rs.filter fun r =>
    it.any (fun x => (idsOf x.json "flags").contains "conflicted") &&
    ((R.anc r.change).getD {}).contains i &&
    r.ids.any (fun f => touches R i f && sameEpisode R rs f i r.change)).map (·.change)
  latest R (direct ++ stale.toList ++ related)

def isOpen (items : List Item) (id : String) :=
  items.any fun it => it.isOpen && it.id == id

def belongs (it : Item) (ws : String) : Bool :=
  strF it.json "workspace" == some ws

/-- Only workspace audit events identify the submitting workspace reliably.
The optional --agent label is independent of that name. -/
def landings (R : Rd) (events : String) (ws : String) : List Nat :=
  (eventsOfKind events "land").filterMap fun e => do
    guard (strF e "workspace" == some ws)
    let n ← numF e "change"
    guard (R.main.contains n)
    return n

/-- A clean writer counts only if it was concurrent with a second writer.
The author's earlier edits to a shared base are not a conflict side. -/
private def concurrentWriter (R : Rd) (n hi : Nat) (f : String) : Bool :=
  let before := (R.anc n).getD {}
  let covered := (R.anc hi).getD {}
  (R.writers (fileKey (itemNumber f))).any fun j =>
    j != n && covered.contains j && !before.contains j &&
      !((R.anc j).getD {}).contains n

/-- A single resolve may close independent conflicts. Each F requires a
concurrent writer of that inode. For L, accept the named landing itself or
an author concurrent with it on a shared F in this resolution episode. -/
def origins (R : Rd) (mine : List Nat) (rs : List Receipt) (id : String) (hi : Nat) : List Nat :=
  let covered := (R.anc hi).getD {}
  if id.startsWith "F" then
    mine.filter fun n =>
      covered.contains n && touches R n id && sameEpisode R rs id n hi &&
        concurrentWriter R n hi id
  else
    let i := itemNumber id
    let files := ((rs.filter (·.change == hi)).flatMap (·.ids)).filter fun f =>
      touches R i f && sameEpisode R rs f i hi
    mine.filter fun n =>
      covered.contains i && covered.contains n &&
        (n == i || (!((R.anc i).getD {}).contains n && !((R.anc n).getD {}).contains i &&
          files.any fun f => touches R n f && sameEpisode R rs f n hi))

def success (byChange : Option Nat) (remaining : List String) (rows : List Reconcile.Row) : Bool :=
  byChange.isSome && remaining.isEmpty && Reconcile.allPreserved rows

theorem success_requires_evidence (c : Option Nat) (left : List String) (rs : List Reconcile.Row)
    (h : success c left rs = true) :
    c ≠ none ∧ left = [] ∧ rs ≠ [] ∧ ∀ r ∈ rs, r.status = .preserved := by
  cases c <;> simp_all [success, Reconcile.allPreserved_iff]

/-- P4 may have substituted a proof before recording the snapshot. The
original proof text is not recoverable from that snapshot alone. -/
private def droppedProofs (events : String) (ns : List Nat) : List Reconcile.Row :=
  (eventsOfKind events "p4").flatMap fun e =>
    if !(numF e "change").any ns.contains then [] else
    match field e "dropped" with
    | some (.arr ds) => ds.map fun d =>
      Reconcile.unknown (splitPath ((strF d "path").getD ""))
        s!"compare the original proof of {(strF d "theorem").getD "theorem"} with head (P4)"
    | _ => [Reconcile.unknown [] "review proof omitted before landing"]

def uncovered (groups : List (String × List Nat)) : List Reconcile.Row :=
  groups.filterMap fun (id,cs) =>
    if cs.isEmpty then some (Reconcile.unknown []
      s!"No matching original landing for {id}. Check workspace status and compare with head.")
    else none

theorem success_requires_origins (c : Option Nat) (left : List String)
    (groups : List (String × List Nat)) (rows : List Reconcile.Row)
    (h : success c left (uncovered groups ++ rows) = true) :
    ∀ id, (id,[]) ∉ groups := by
  intro id hmem
  let row := Reconcile.unknown []
    s!"No matching original landing for {id}. Check workspace status and compare with head."
  have hr : row ∈ uncovered groups := List.mem_filterMap.mpr ⟨(id,[]), hmem, rfl⟩
  have absurd := (success_requires_evidence _ _ _ h).2.2.2 row (List.mem_append_left _ hr)
  contradiction

/-- A refreshed base contains every live file and tree conflict. Agent.undecided
requires the resolver to decide them together. Dropped edits and stale-only
landings retain their own links. -/
def joint (items : List Item) : List String :=
  (items.filter fun it => it.isOpen &&
    (strF it.json "kind").any (fun k => k == "file" || k == "tree")).map (·.id)

def groupIds (items : List Item) (ids : List String) : List String :=
  let part := Claims.expand items ids
  if (joint items).any part.contains then Claims.expand items (part ++ joint items) else part

/-! ## Handoff to a worker that lost the race
The reconciliation compares an original landing with the current head. It
cannot say whether the resolver or a later landing changed an edit. `inspect`
also compares with the resolution's own snapshot. Only that explicit request
reads the extra snapshot. -/

/-- The change whose snapshot shows the finished resolution. The CLI can
append file modes as a direct successor. None when that successor also
merged other work. -/
def settled (R : Rd) (c : Nat) : Option Nat :=
  if !R.main.contains (c+1) then some c else
  match R.obj c, R.obj (c+1) with
  | some o, some m =>
    if !Reconcile.modeCompanion o m then some c
    else if m.deps == [c] then some (c+1) else none
  | _, _ => none

/-- The existing landing report, with snapshot `c` in place of the head. -/
def atResolution (R : Rd) (c n : Nat) : List Reconcile.Row :=
  Reconcile.report R.main R.obj (readView R) (Thunk.mk fun _ => readView R c) n

theorem atResolution_eq {R : Rd} {st : FState} (hr : R.Agrees st) (hi : st.Inv) (c n : Nat) :
    atResolution R c n =
      Reconcile.report st.main (fun i => st.changes[i]?) (fun i => ReadView.of (st.changeView i))
        (Thunk.mk fun _ => ReadView.of (st.changeView c)) n := by
  unfold atResolution
  rw [hr.main, funext hr.obj, funext (readView_eq hr hi)]

structure Handoff where
  change : Nat
  workspace : String
  ids : List String
  parents : List Nat
  landedAfter : Nat
  rows : List Reconcile.Row
  changedAfter : List String

/-- One entry per resolving change of the requested ids. `now` holds the
comparison with head already computed for the ordinary receipt. -/
def handoffs (R : Rd) (outcomes : List (String × Option Nat)) (groups : List (String × List Nat))
    (now : List (Nat × List Reconcile.Row)) : List Handoff :=
  (outcomes.filterMap (·.2)).eraseDups.map fun c =>
    let ids := (outcomes.filter fun x => x.2 == some c).map (·.1)
    let ns := ((groups.filter fun g => ids.contains g.1).flatMap (·.2)).eraseDups
    let view := settled R c
    let held : List (Nat × List Reconcile.Row) := ns.map fun n =>
      (n, match view with
        | some v => atResolution R v n
        | none => [Reconcile.unknown [] s!"inspect mode change {c+1} on multiple parents"])
    let later := held.flatMap fun x =>
      let cur := (now.lookup x.1).getD []
      (x.2.filter fun r => r.status == .preserved &&
        cur.any fun y => y.path == r.path && y.status != .preserved).map fun r => pathStr r.path
    let rows := held.flatMap fun x => x.2.map fun r =>
      {r with intended := "", reason := s!"change {x.1}: {r.reason.replace "head" "resolution"}"}
    { change := c, ids := ids
      workspace := (R.obj c).elim "" (·.info.agent)
      parents := (R.obj c).elim [] (·.deps)
      landedAfter := R.main.size - (R.main.toList.idxOf (view.getD c) + 1)
      rows := if ns.isEmpty then
        [Reconcile.unknown [] "no matching original landing from this workspace"] else rows
      changedAfter := later.eraseDups }

def Handoff.json (h : Handoff) : J :=
  .obj [("change",.num h.change), ("workspace",.str h.workspace), ("ids",strings h.ids),
    ("parents",.arr (h.parents.map J.num)), ("landed_after",.num h.landedAfter),
    ("at_resolution",Reconcile.json h.rows), ("changed_after",strings h.changedAfter)]

def Handoff.render (h : Handoff) : String :=
  let ids := " ".intercalate h.ids
  let parents := " ".intercalate (h.parents.map toString)
  s!"\nresolution {h.change} by {h.workspace} closed {ids} (parents {parents}, {h.landedAfter} landed after)" ++
    String.join (h.rows.map fun r =>
      s!"\n  {r.status.label} {pathStr r.path} ({r.reason})" ++
      (if r.delta.isEmpty then "" else "\n  resolution -> intended (review before applying)\n" ++ r.delta)) ++
    (if h.changedAfter.isEmpty then "" else
      "\n  changed by a later landing: " ++ " ".intercalate h.changedAfter)

def already (R : Rd) (items : List Item) (rs : List Receipt) (events : String)
    (q : Request) (closed : List String) (replayed : Option Nat := none) : Reply :=
  let outcomes := closed.map fun id => (id,resolver R items rs id)
  let changes := (outcomes.filterMap (·.2)).eraseDups
  let byChange := if outcomes.all (·.2.isSome) then latest R changes else none
  let related := rs.filter (fun r => changes.contains r.change)
  let ids := (q.ids ++ related.flatMap (·.ids)).eraseDups
  let mine := landings R events q.ws
  let groups := outcomes.map fun (id,c) =>
    (id, c.elim [] fun n => origins R mine rs id n)
  let ns := (groups.flatMap Prod.snd).eraseDups
  let own := items.filter fun it => it.isOpen &&
    (belongs it q.ws || (it.id.startsWith "L" && mine.contains (itemNumber it.id)))
  let remaining := (groupIds items (ids ++ own.map (·.id))).filter (isOpen items)
  let compared := ns.map fun n => (n, Reconcile.fromLanding R n)
  let rows := uncovered groups ++ droppedProofs events ns ++ compared.flatMap fun x =>
    x.2.map fun r => {r with reason := s!"change {x.1}: {r.reason}"}
  let code := if success byChange remaining rows then 0 else 5
  let msg := (byChange.elim "resolution provenance incomplete" fun n => s!"resolved by change {n}") ++
    ". Local files unchanged.\n" ++ Reconcile.render rows ++
    (if code == 0 then "\nRerun checks on head." else
     s!"\nReview mochi workspace status {q.ws} and the deltas before continuing. Do not retry closed ids.")
  let found := if q.op == "inspect" then handoffs R outcomes groups compared else []
  let msg := msg ++ String.join (found.map Handoff.render)
  reply q "already_resolved" code msg ids remaining none
    ([("resolved",strings closed), ("resolved_by",number byChange), ("replayed_change",number replayed),
     ("resolutions",.obj (outcomes.map fun (id,n) => (id,number n))),
     ("original_changes",.arr (ns.map J.num)), ("reconciliation",Reconcile.json rows)] ++
     (if q.op == "inspect" then [("handoff",.arr (found.map Handoff.json))] else []))

#print axioms success_requires_evidence
#print axioms success_requires_origins
#print axioms atResolution_eq
end Mochi.Coord
