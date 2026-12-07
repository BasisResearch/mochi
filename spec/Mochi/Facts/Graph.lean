import Mochi.Search.Proof.Closure
import Mochi.Spec.Facts

/-!
# The fact graph read off a Lean environment

`RawDecl` is one constant as the elaborator left it: its name, what kind of
constant it is, the hash of its elaborated statement, the hash of its value
(`none` for theorems, whose proofs are irrelevant, and for axioms), the
constants it mentions, and where it was written. A `Raw` report covers the
whole environment, imports included, so the closures below are defined.

The derived facts:

* `Uses G a b`: `a` mentions `b`, and `b` is a constant of the report.
  `Graph.uses` is this relation, read off the entry (`mem_uses`).
* `Graph.deps n`: what `n` depends on, transitively (`mem_deps`:
  `Relation.TransGen (Uses G)`). It walks the proved worklist closure of C9
  (`Search.reach`, `Search.mem_reach`).
* `Graph.axiomsOf n`: the axioms `n`'s proof uses, as `CollectAxioms` does:
  the axioms `n` reaches, plus `n` itself if it is one (`mem_axiomsOf`).
  Computed by reachability *backwards* from each axiom, because a report has
  a handful of axioms and hundreds of thousands of constants.
* `Graph.hasSorry n`: `sorryAx` is among them, which is exactly Lean's
  notion of an unfinished proof (`hasSorry_iff`). So an obligation is a
  declaration whose proof really uses `sorry`, not one whose text mentions
  the word.
* `factsOf G`: the `LeanFacts.Facts` of the declarations written in the
  repository (those with a file), which is what gates P1–P3 read.

Names are strings here, so nothing in this file depends on Lean's own
`Name`; `Facts/FromEnv.lean` builds a `Raw` from an `Environment`.
-/

namespace Mochi.Facts

open Mochi.Impl Mochi.Search

/-- What kind of constant a declaration is. -/
inductive Kind where
  /-- An `axiom`, including `sorryAx`. -/
  | ax
  /-- A `theorem`. -/
  | thm
  /-- A definition, abbreviation, instance or structure projection. -/
  | defn
  /-- A constructor, recursor, inductive type or quotient primitive. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- One constant, as read off the environment. -/
structure RawDecl where
  /-- The fully qualified name. -/
  name : String
  kind : Kind
  /-- Hex of the elaborated statement hash (`Facts/Expr.lean`). -/
  stmt : String
  /-- Hex of the value hash; `none` for theorems and axioms. -/
  value : Option String
  /-- The constants its statement and value mention. -/
  refs : List String
  /-- The repository file its module came from; `[]` for a constant imported
  from the toolchain. -/
  file : List String
  /-- Written in that file, with a source range. A constant the elaborator
  generated (a recursor, a `sizeOf` instance) has none, so it is in the graph,
  which the closures need, but not in the facts a gate reads. -/
  written : Bool
  /-- First and last line of its source range (0 if it has none). -/
  line : Nat
  endLine : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A whole environment's worth of constants. -/
abbrev Raw := List RawDecl

def RawDecl.isAx (d : RawDecl) : Bool := d.kind == .ax
def RawDecl.isThm (d : RawDecl) : Bool := d.kind == .thm

/-- `sorryAx`, the axiom an unfinished proof uses: the spec's own name for it. -/
def sorryAxName : String := LeanFacts.sorryAx

/-! ## The name index -/

def nameStep (ds : Array RawDecl) (m : Std.HashMap String (List Nat)) (i : Nat) :
    Std.HashMap String (List Nat) :=
  match ds[i]? with
  | some d => m.insert d.name (i :: m.getD d.name [])
  | none => m

/-- Declaration numbers by name. -/
def byName (ds : Array RawDecl) : Std.HashMap String (List Nat) :=
  (List.range ds.size).foldl (nameStep ds) {}

theorem mem_byName_foldl (ds : Array RawDecl) (k : String) (j : Nat) :
    ∀ (L : List Nat) (m : Std.HashMap String (List Nat)),
      j ∈ (L.foldl (nameStep ds) m).getD k [] ↔
      j ∈ m.getD k [] ∨ (j ∈ L ∧ ∃ e, ds[j]? = some e ∧ e.name = k)
  | [], m => by simp
  | i :: L, m => by
    rw [List.foldl_cons, mem_byName_foldl ds k j L, nameStep]
    cases hi : ds[i]? with
    | none =>
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2⟩
      · rintro (h | ⟨rfl | h1, e, he, hk⟩)
        · exact Or.inl h
        · rw [hi] at he; cases he
        · exact Or.inr ⟨h1, e, he, hk⟩
    | some d =>
      simp only [Std.HashMap.getD_insert, List.mem_cons]
      by_cases hk : d.name = k
      · subst hk
        simp only [beq_self_eq_true, ite_true, List.mem_cons]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨Or.inl rfl, d, hi, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨rfl | h1, h2⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨h1, h2⟩
      · have hne : ¬ ((d.name == k) = true) := by simpa using hk
        simp only [hne]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨rfl | h1, e, he, hk'⟩)
          · exact Or.inl h
          · rw [hi] at he; cases he; exact absurd hk' hk
          · exact Or.inr ⟨h1, e, he, hk'⟩

theorem mem_byName (ds : Array RawDecl) (k : String) (j : Nat) :
    j ∈ (byName ds).getD k [] ↔ ∃ e, ds[j]? = some e ∧ e.name = k := by
  unfold byName
  rw [mem_byName_foldl]
  simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or, List.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨e, he, hk⟩
    exact ⟨(Array.getElem?_eq_some_iff.1 he).1, e, he, hk⟩

/-! ## The last-component index

A search asks for `load`, not `Mochi.Impl.Cli.load`, so names are looked up
by dotted suffix. Grouping declarations by their last component makes that a
lookup plus a filter over the candidates, as C9's `byLast` does
(`mem_byLast`, `mem_defs`). -/

/-- A name's components. -/
def comps (n : String) : List String := (n.splitOn ".").filter (!·.isEmpty)

def lastComp (n : String) : String := (comps n).getLast?.getD ""

/-- `q` refers to `n`: a nonempty suffix of it, by components, as C9's
`Search.RefersTo`. -/
def Refers (q n : String) : Prop := Search.RefersTo (comps q) (comps n)

instance (q n : String) : Decidable (Refers q n) := by unfold Refers; infer_instance

def lastStep (ds : Array RawDecl) (m : Std.HashMap String (List Nat)) (i : Nat) :
    Std.HashMap String (List Nat) :=
  match ds[i]? with
  | some d => m.insert (lastComp d.name) (i :: m.getD (lastComp d.name) [])
  | none => m

/-- Declaration numbers by last name component. -/
def byLast (ds : Array RawDecl) : Std.HashMap String (List Nat) :=
  (List.range ds.size).foldl (lastStep ds) {}

theorem mem_byLast_foldl (ds : Array RawDecl) (k : String) (j : Nat) :
    ∀ (L : List Nat) (m : Std.HashMap String (List Nat)),
      j ∈ (L.foldl (lastStep ds) m).getD k [] ↔
      j ∈ m.getD k [] ∨ (j ∈ L ∧ ∃ e, ds[j]? = some e ∧ lastComp e.name = k)
  | [], m => by simp
  | i :: L, m => by
    rw [List.foldl_cons, mem_byLast_foldl ds k j L, lastStep]
    cases hi : ds[i]? with
    | none => grind
    | some d =>
      simp only [Std.HashMap.getD_insert, List.mem_cons]
      by_cases hk : lastComp d.name = k
      · subst hk
        simp only [beq_self_eq_true, ite_true, List.mem_cons]
        grind
      · have hne : ¬ ((lastComp d.name == k) = true) := by simpa using hk
        simp only [hne, ite_false]
        grind

theorem mem_byLast (ds : Array RawDecl) (k : String) (j : Nat) :
    j ∈ (byLast ds).getD k [] ↔ ∃ e, ds[j]? = some e ∧ lastComp e.name = k := by
  unfold byLast
  rw [mem_byLast_foldl]
  simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or, List.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨e, he, hk⟩
    exact ⟨(Array.getElem?_eq_some_iff.1 he).1, e, he, hk⟩

/-! ## The graph -/

structure Graph where
  decls : Array RawDecl
  names : Std.HashMap String (List Nat)
  /-- `adj[i]`: the numbers of the constants `i` mentions. -/
  adj : Array (List Nat)
  /-- The converse of `adj`. -/
  bwd : Array (List Nat)
  /-- `axOf[i]`: the axioms declaration `i` uses. -/
  axOf : Array (List String)
  /-- Declaration numbers by last name component, for suffix lookup. -/
  lasts : Std.HashMap String (List Nat)

namespace Graph

/-- The axioms of a report, with their numbers. -/
def axEntries (ds : Array RawDecl) : List (Nat × String) :=
  (List.range ds.size).filterMap fun i => match ds[i]? with
    | some d => if d.isAx then some (i, d.name) else none
    | none => none

/-- Mark `a` on every declaration that reaches the axiom numbered `i`, and on
`i` itself. -/
def axStep (bwd : Array (List Nat)) (acc : Array (List String)) (ia : Nat × String) :
    Array (List String) :=
  let acc := acc.modify ia.1 (ia.2 :: ·)
  (reach bwd ia.1).foldl (fun acc j => acc.modify j (ia.2 :: ·)) acc

def of (G : Raw) : Graph :=
  let ds := G.toArray
  let nm := byName ds
  let adj := (G.map fun d => d.refs.flatMap fun r => nm.getD r []).toArray
  let bwd := reverseAdj adj
  { decls := ds, names := nm, adj := adj, bwd := bwd, lasts := byLast ds
    axOf := (axEntries ds).foldl (axStep bwd) (Array.replicate ds.size []) }

variable (g : Graph)

/-- The number of the declaration called `n` (the first, if a report repeats a
name). -/
def num? (n : String) : Option Nat := (g.names.getD n []).head?

def at? (i : Nat) : Option RawDecl := g.decls[i]?

def find? (n : String) : Option RawDecl := (g.num? n).bind g.at?

/-- The declarations `q` refers to: only the candidates with `q`'s last
component are examined. -/
def defs (q : String) : List String :=
  (g.lasts.getD (lastComp q) []).filterMap fun i =>
    match g.at? i with
    | some d => if Refers q d.name then some d.name else none
    | none => none

/-- What `n` mentions. -/
def uses (n : String) : List String :=
  match g.find? n with
  | some d => d.refs.filter fun r => !(g.names.getD r []).isEmpty
  | none => []

/-- What `n` depends on, transitively. -/
def deps (n : String) : List String :=
  match g.num? n with
  | some i => (reach g.adj i).filterMap fun j => (g.at? j).map (·.name)
  | none => []

/-- The axioms `n` uses, as `CollectAxioms` collects them. -/
def axiomsOf (n : String) : List String :=
  match g.num? n with
  | some i => (g.axOf[i]?).getD []
  | none => []

/-- `n`'s proof is unfinished. -/
def hasSorry (n : String) : Bool := (g.axiomsOf n).contains sorryAxName

/-- The declarations of the repository whose proof is unfinished. -/
def sorries : List String :=
  (g.decls.toList.filter fun d => d.written && g.hasSorry d.name).map (·.name)

/-- What depends on `n`, transitively: the converse of `deps`. -/
def dependents (n : String) : List String :=
  match g.num? n with
  | some i => (reach g.bwd i).filterMap fun j => (g.at? j).map (·.name)
  | none => []

end Graph

/-! ## What the graph means -/

/-- `a` mentions `b`, and `b` is a constant of the report. -/
def Uses (G : Raw) (a b : String) : Prop :=
  (∃ d ∈ G, d.name = a ∧ b ∈ d.refs) ∧ ∃ e ∈ G, e.name = b

/-- `a` is an axiom of the report. -/
def IsAx (G : Raw) (a : String) : Prop := ∃ d ∈ G, d.name = a ∧ d.isAx

/-- The facts of the declarations written in the repository. -/
def factsOf (G : Raw) : LeanFacts.Facts :=
  let g := Graph.of G
  (G.filter (·.written)).map fun d =>
    ⟨d.name, d.stmt, d.refs, g.axiomsOf d.name, d.isThm⟩

end Mochi.Facts
