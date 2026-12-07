import Mochi.Search.Spec
import Std.Data.HashMap

/-!
# The search index

Built once from a `Source` (`Index.build`), then queried without rescanning
files or the log:

* `prov` maps each line id to the first change that inserted it, `info` each
  change id to its provenance (`ProvIx`, maintained one change at a time:
  `ProvIx.add`);
* `decls` is the declaration table; `byLast` maps a last name component to
  the declarations with that last component, so resolving a token looks at
  its candidates only;
* `fwd[i]` is what declaration `i` uses and `bwd[j]` what uses `j`;
  `closure` walks either for dependencies and dependents.

Each query is proved equal to its specification (`Search/Proof.lean`).
-/

namespace Mochi.Search

open Mochi.Impl

/-! ## Provenance index -/

structure ProvIx where
  prov : Std.HashMap Nat ChangeId := {}
  info : Std.HashMap ChangeId Meta := {}

/-- Index one more change (the next in log order). -/
def ProvIx.add (ix : ProvIx) (c : ChangeRec) : ProvIx :=
  { prov := c.ins.foldl (fun m x => m.insertIfNew x c.id) ix.prov
    info := ix.info.insertIfNew c.id c.info }

def ProvIx.build (cs : List ChangeRec) : ProvIx := cs.foldl ProvIx.add {}

/-- Which change produced line `x`, with its provenance. -/
def ProvIx.who (ix : ProvIx) (x : Nat) : Option (ChangeId × Meta) := do
  let i ← ix.prov[x]?
  let m ← ix.info[i]?
  pure (i, m)

/-! ## Reachability over an adjacency array -/

theorem count_set_true (vis : Array Bool) (v : Nat) (h : v < vis.size) (hv : vis[v] = false) :
    (vis.set v true h).toList.count false + 1 = vis.toList.count false := by
  rw [Array.toList_set, List.count_set (by simpa using h)]
  have hv' : vis.toList[v]'(by simpa using h) = false := by simpa using hv
  have hpos : 0 < vis.toList.count false :=
    List.count_pos_iff.2 (hv' ▸ List.getElem_mem (l := vis.toList) (by simpa using h))
  rw [hv']
  have e1 : ((false == false) = true) = True := by decide
  have e2 : ((true == false) = true) = False := by decide
  simp only [e1, e2, ite_true, ite_false]
  omega

/-- Visit everything reachable from `work`, marking `vis`. -/
def closure (adj : Array (List Nat)) (vis : Array Bool) : List Nat → Array Bool
  | [] => vis
  | v :: w =>
    if h : v < vis.size then
      if hv : vis[v] then closure adj vis w
      else closure adj (vis.set v true h) ((adj[v]?.getD []) ++ w)
    else closure adj vis w
termination_by work => (vis.toList.count false, work.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    have := count_set_true vis v h (by simpa using hv)
    omega
  · exact Prod.Lex.right _ (by simp)

/-- The nodes reachable from `a` by one or more edges. -/
def reach (adj : Array (List Nat)) (a : Nat) : List Nat :=
  let vis := closure adj (Array.replicate adj.size false) (adj[a]?.getD [])
  (List.range adj.size).filter fun j => vis[j]?.getD false

/-! ## Declaration index -/

def lastComp (n : Name) : String := n.getLast?.getD ""

def groupStep (ds : Array Decl) (m : Std.HashMap String (List Nat)) (i : Nat) :
    Std.HashMap String (List Nat) :=
  match ds[i]? with
  | some d => m.insert (lastComp d.name) (i :: m.getD (lastComp d.name) [])
  | none => m

/-- Group declaration numbers by last component. -/
def groupByLast (ds : Array Decl) : Std.HashMap String (List Nat) :=
  (List.range ds.size).foldl (groupStep ds) {}

/-- `bwd` from `fwd`: `j ∈ bwd[i] ↔ i ∈ fwd[j]` for in-range `i`. -/
def reverseAdj (fwd : Array (List Nat)) : Array (List Nat) :=
  (List.range fwd.size).foldl (fun acc j =>
    ((fwd[j]?).getD []).foldl (fun acc i => acc.modify i (j :: ·)) acc)
    (Array.replicate fwd.size [])

structure Index where
  provIx : ProvIx
  files : List File
  decls : Array Decl
  byLast : Std.HashMap String (List Nat)
  fwd : Array (List Nat)
  bwd : Array (List Nat)

namespace Index

/-- The declarations whose name satisfies `P` among those with `t`'s last
component. -/
def candidatesIn (ds : Array Decl) (byLast : Std.HashMap String (List Nat)) (t : Name)
    (P : Name → Bool) : List Nat :=
  (byLast.getD (lastComp t) []).filter fun j => match ds[j]? with
    | some e => P e.name
    | none => false

def usesIn (ds : Array Decl) (byLast : Std.HashMap String (List Nat)) (i : Nat) : List Nat :=
  match ds[i]? with
  | some d => ((d.toks.flatMap fun t => candidatesIn ds byLast t (fun n => decide (Resolves d t n))).filter
      (· != i)).eraseDups
  | none => []

def build (src : Source) : Index :=
  let ds := src.decls.toArray
  let byLast := groupByLast ds
  let fwd := Array.ofFn (n := ds.size) fun i => usesIn ds byLast i
  { provIx := ProvIx.build src.changes, files := src.files, decls := ds, byLast, fwd,
    bwd := reverseAdj fwd }

variable (ix : Index)

/-! ## Queries -/

def who (x : Nat) : Option (ChangeId × Meta) := ix.provIx.who x

/-- Each line of the head file at `path`: its id, its text, and who produced it. -/
def blame (path : List String) : Option (List (Nat × Bytes × Option (ChangeId × Meta))) :=
  (ix.files.find? (·.1 == path)).map fun f => f.2.map fun (x, t) => (x, t, ix.who x)

/-- The declarations `q` refers to (only the candidates with `q`'s last
component are examined). -/
def defs (q : Name) : List Nat := candidatesIn ix.decls ix.byLast q fun n => decide (RefersTo q n)

def uses (i : Nat) : List Nat := (ix.fwd[i]?).getD []

def usedBy (j : Nat) : List Nat := (ix.bwd[j]?).getD []

def deps (i : Nat) : List Nat := reach ix.fwd i

def dependents (j : Nat) : List Nat := reach ix.bwd j

def decl (i : Nat) : Option Decl := ix.decls[i]?

def hasSorry (i : Nat) : Bool := match ix.decls[i]? with
  | some d => d.toks.contains ["sorry"]
  | none => false

/-- The obligations: declarations mentioning `sorry`. -/
def sorries : List Nat := (List.range ix.decls.size).filter ix.hasSorry

/-- The obligations a declaration depends on. -/
def sorryDeps (i : Nat) : List Nat := (ix.deps i).filter ix.hasSorry

def declIdsIx (q : Name) : List Nat := (ix.defs q).flatMap fun i => ((ix.decls[i]?).map (·.ids)).getD []

/-- Lines of `q` in `b` that are not lines of `q` in `a`, each with who
produced it; and lines of `q` in `a` that are gone in `b`. -/
def declDiff (a b : Index) (q : Name) : List Nat × List Nat :=
  let ia := a.declIdsIx q
  let ib := b.declIdsIx q
  (ib.filter (!ia.contains ·), ia.filter (!ib.contains ·))

end Index
end Mochi.Search
