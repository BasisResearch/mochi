import Mochi.Search.Index
import Mochi.Impl.Fast.Cli

/-!
# `mochi search`: queries from the index

The executable loads the repository with the fast store (`FState.load`),
reads its source off it (`fastSource`), builds the index and answers one
query. `Search/Proof.lean` proves that on twin repositories the fast source
is the reference `Source.ofState` (`fastSource_twin`), so the index the
binary queries is the function of the log that `index_eq_f_log` names, and
each query is its specification.

```
mochi search blame PATH        each line: id, change, agent, intent | text
mochi search who ID            the change, agent and intent behind line ID
mochi search defs NAME         declarations NAME refers to
mochi search uses NAME         what they use
mochi search used-by NAME      what uses them
mochi search deps NAME         everything they depend on (transitively)
mochi search dependents NAME   everything that depends on them
mochi search sorries           declarations that mention `sorry`
mochi search sorry-deps NAME   the obligations NAME depends on
mochi search history NAME A B  lines of NAME added and removed from change A to change B
```
-/

namespace Mochi.Search

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-! ## The fast source -/

def ChangeRec.ofCObj (o : CObj) : ChangeRec :=
  ⟨o.id, o.info, o.edits.flatMap fun e => match e with
    | .line _ _ i (.ins _ _) => [i]
    | _ => []⟩

def fastFiles (v : FView) : List File :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t => (liveFiles tops t).filterMap fun (f, p) => (v.fileLines f).map (p, ·)

def fastChanges (st : FState) : List ChangeRec :=
  st.storeOrder.toList.filterMap fun c => st.changes[c]?.map ChangeRec.ofCObj

def fastSource (st : FState) (v : FView) : Source := ⟨fastChanges st, fastFiles v⟩

/-! ## Commands -/

inductive Query where
  | blame (path : String)
  | who (x : Nat)
  | defs (q : String)
  | uses (q : String)
  | usedBy (q : String)
  | deps (q : String)
  | dependents (q : String)
  | sorries
  | sorryDeps (q : String)
  | history (q : String) (a b : ChangeId)

def parseQuery : List String → Option Query
  | ["blame", p] => some (.blame p)
  | ["who", x] => x.toNat?.map .who
  | ["defs", q] => some (.defs q)
  | ["uses", q] => some (.uses q)
  | ["used-by", q] => some (.usedBy q)
  | ["deps", q] => some (.deps q)
  | ["dependents", q] => some (.dependents q)
  | ["sorries"] => some .sorries
  | ["sorry-deps", q] => some (.sorryDeps q)
  | ["history", q, a, b] => do pure (.history q (← a.toNat?) (← b.toNat?))
  | _ => none

def searchUsage : String :=
  "usage: mochi search blame PATH | who ID | defs NAME | uses NAME | used-by NAME | deps NAME | " ++
  "dependents NAME | sorries | sorry-deps NAME | history NAME A B\n"

def nameOf (q : String) : Name := (q.splitOn ".").filter (· ≠ "")

def nameStr (n : Name) : String := ".".intercalate n

def showWho : Option (ChangeId × Meta) → String
  | some (c, m) => s!"change {c} by {m.agent}{if m.intent.isEmpty then "" else " " ++ m.intent}"
  | none => "no change"

def declLine (ix : Index) (i : Nat) : String :=
  match ix.decl i with
  | some d =>
    let by_ := match d.ids.head? with
      | some x => showWho (ix.who x)
      | none => ""
    s!"{nameStr d.name}  {pathStr d.path}:{d.line}  {d.kind}  ({by_})\n"
  | none => ""

def listDecls (ix : Index) (is : List Nat) : List Action :=
  if is.isEmpty then [say "none\n"] else is.map (say ∘ declLine ix)

/-- Answer a query from an index over each declaration `q` names. -/
def perDecl (ix : Index) (q : String) (f : Nat → List Nat) : List Action :=
  match ix.defs (nameOf q) with
  | [] => [.err s!"no declaration {q}\n"]
  | ds => ds.flatMap fun i => say s!"== {declLine ix i}" :: listDecls ix (f i)

def answer (ix : Index) (st : FState) : Query → List Action
  | .blame p => match ix.blame (p.splitOn "/") with
    | none => [.err s!"no clean file {p} at the head\n"]
    | some ls => ls.map fun (x, t, w) =>
        .out ((s!"{x}  {showWho w} | ").toUTF8.toList ++ t ++ [10])
  | .who x => [say s!"{showWho (ix.who x)}\n"]
  | .defs q => listDecls ix (ix.defs (nameOf q))
  | .uses q => perDecl ix q ix.uses
  | .usedBy q => perDecl ix q ix.usedBy
  | .deps q => perDecl ix q ix.deps
  | .dependents q => perDecl ix q ix.dependents
  | .sorries => listDecls ix ix.sorries
  | .sorryDeps q => perDecl ix q ix.sorryDeps
  | .history q a b =>
    if !(st.mainSet.contains a && st.mainSet.contains b) then [.err "both changes must have landed\n"] else
    let ia := Index.build (fastSource st (st.changeView a))
    let ib := Index.build (fastSource st (st.changeView b))
    let (added, removed) := Index.declDiff ia ib (nameOf q)
    let text (v : FView) (x : Nat) : Bytes := ((v.texts[x]?).map (·.toList)).getD []
    let line (sign : String) (x : Nat) : Action :=
      .out ((s!"{sign} {x}  {showWho (ix.who x)} | ").toUTF8.toList ++ text st.headView x ++ [10])
    added.map (line "+") ++ removed.map (line "-")

/-- `mochi search ARGS` on the bytes of the two repository files. -/
def run (args : List String) (objBytes logBytes : Bytes) : List Action :=
  match parseQuery args with
  | none => [.err searchUsage]
  | some q => match FState.load objBytes logBytes with
    | .error e => [.err (e ++ "\n")]
    | .ok st => answer (Index.build (fastSource st st.headView)) st q

end Mochi.Search
