import Mochi.Facts.Expr
import Mochi.Facts.Graph
import Lean.Declaration

/-!
# One constant, as the facts read it

`ofConst` turns a `Lean.ConstantInfo` into a `RawDecl`: a pure function of
what the elaborator left in the environment. The shell's only job is to
enumerate the environment and call this (`docs/TCB.md`).

* The **statement** is `Facts/Expr.lean`'s hash of the elaborated type, so
  equal statement hashes mean the same statement (`exprHash_inj`).
* The **value** hash is recorded for definitions, where unfolding matters,
  and not for theorems and axioms, where the proof is irrelevant. This is
  the `DeclFact` interface C14 was written against
  (`docs/proof-plan-c14.md`).
* The **references** are exactly the constants Lean's `CollectAxioms` walks:
  an axiom's type; a definition's, theorem's or opaque constant's type and
  value; a constructor's or recursor's type; an inductive type's type and its
  constructors; nothing for the quotient primitives. So the axiom closure of
  `Facts/Graph.lean` is Lean's own (checked against `Lean.collectAxioms` in
  `FactsCheck.lean`).
* The **file** is the repository module the constant came from, and the lines
  its source range. A constant the elaborator generated has no range, so it is
  `written := false`: in the graph, which the closures need, but not in the
  facts a gate reads.
-/

namespace Mochi.Facts

open Mochi.Impl
open Lean (Name Expr ConstantInfo)

/-- A name as a dotted string, as C9 writes it (`Agent.nameStr`). -/
def nameStr (n : Name) : String :=
  ".".intercalate ((nameParts n).map fun p => if p.isStr then p.s else toString p.k)

def hexDigit (k : Nat) : Char :=
  if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)

def hexStr (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

/-- A declaration's statement hash, as the facts record it. -/
def stmtOf (e : Expr) : String := hexStr (exprHash e)

def kindOf : ConstantInfo → Kind
  | .axiomInfo _ => .ax
  | .thmInfo _ => .thm
  | .defnInfo _ => .defn
  | .opaqueInfo _ => .defn
  | .quotInfo _ => .other
  | .inductInfo _ => .other
  | .ctorInfo _ => .other
  | .recInfo _ => .other

/-- The value hash: definitions have one, theorems and axioms do not. -/
def valueOf : ConstantInfo → Option String
  | .defnInfo v => some (stmtOf v.value)
  | .opaqueInfo v => some (stmtOf v.value)
  | _ => none

/-- The constants a declaration refers to, exactly as `CollectAxioms` walks
them. -/
def refsOf : ConstantInfo → List Name
  | .axiomInfo v => constsOf v.type
  | .defnInfo v => constsAux v.type (constsOf v.value)
  | .thmInfo v => constsAux v.type (constsOf v.value)
  | .opaqueInfo v => constsAux v.type (constsOf v.value)
  | .quotInfo _ => []
  | .ctorInfo v => constsOf v.type
  | .recInfo v => constsOf v.type
  | .inductInfo v => constsAux v.type v.ctors

/-- `refsOf` is the constants `CollectAxioms` walks, in `exprConsts` terms. -/
theorem refsOf_eq : ∀ ci : ConstantInfo, refsOf ci = match ci with
    | .axiomInfo v => exprConsts v.type
    | .defnInfo v => exprConsts v.type ++ exprConsts v.value
    | .thmInfo v => exprConsts v.type ++ exprConsts v.value
    | .opaqueInfo v => exprConsts v.type ++ exprConsts v.value
    | .quotInfo _ => []
    | .ctorInfo v => exprConsts v.type
    | .recInfo v => exprConsts v.type
    | .inductInfo v => exprConsts v.type ++ v.ctors
  | .axiomInfo v => constsOf_eq v.type
  | .defnInfo v => by rw [refsOf, constsAux_eq, constsOf_eq]
  | .thmInfo v => by rw [refsOf, constsAux_eq, constsOf_eq]
  | .opaqueInfo v => by rw [refsOf, constsAux_eq, constsOf_eq]
  | .quotInfo _ => rfl
  | .ctorInfo v => constsOf_eq v.type
  | .recInfo v => constsOf_eq v.type
  | .inductInfo v => by rw [refsOf, constsAux_eq]

/-- One constant as a `RawDecl`, given the names it refers to. `file` is
empty for a generated or imported constant, which keeps it out of the facts a
gate reads.

The shell passes `refsOf ci` with duplicates removed: one constant of Lean's
library can mention the same constant tens of thousands of times, and keeping
them all costs tens of gigabytes. Nothing depends on which it passes, because
the graph reads `refs` by membership only (`uses_congr_refs`). -/
def ofConstWith (file : List String) (line endLine : Nat) (refs : List Name) (n : Name)
    (ci : ConstantInfo) : RawDecl :=
  { name := nameStr n
    kind := kindOf ci
    stmt := stmtOf ci.type
    value := valueOf ci
    refs := refs.map nameStr
    file := file
    written := true
    line := line
    endLine := endLine }

/-- A constant the elaborator generated in a repository module: it belongs to
the module's file but was not written there, so it is in the graph and not in
the facts. -/
def ofGeneratedWith (file : List String) (refs : List Name) (n : Name)
    (ci : ConstantInfo) : RawDecl :=
  { name := nameStr n
    kind := kindOf ci
    stmt := ""
    value := none
    refs := refs.map nameStr
    file := file
    written := false
    line := 0
    endLine := 0 }

/-- One constant as a `RawDecl`. -/
def ofConst (file : List String) (line endLine : Nat) (n : Name) (ci : ConstantInfo) : RawDecl :=
  ofConstWith file line endLine (refsOf ci) n ci

/-- An imported or generated constant, as the graph needs it: its kind and
its references, with no hashes. Its statement is never read, because a
declaration with no file is not in `factsOf` (`mem_factsOf`), and hashing
every constant of the prelude would cost more than elaborating the
repository. -/
def ofImportedWith (refs : List Name) (n : Name) (ci : ConstantInfo) : RawDecl :=
  { name := nameStr n
    kind := kindOf ci
    stmt := ""
    value := none
    refs := refs.map nameStr
    file := []
    written := false
    line := 0
    endLine := 0 }

def ofImported (n : Name) (ci : ConstantInfo) : RawDecl := ofImportedWith (refsOf ci) n ci

theorem ofImported_file (n : Name) (ci : ConstantInfo) : (ofImported n ci).file = [] := rfl

theorem ofImportedWith_file (refs : List Name) (n : Name) (ci : ConstantInfo) :
    (ofImportedWith refs n ci).file = [] := rfl

theorem mem_refs_ofConstWith {file : List String} {line endLine : Nat} {refs : List Name}
    {n : Name} {ci : ConstantInfo} {r : String} :
    r ∈ (ofConstWith file line endLine refs n ci).refs ↔ ∃ m ∈ refs, nameStr m = r := by
  simp [ofConstWith]

theorem ofConst_name (file : List String) (line endLine : Nat) (n : Name) (ci : ConstantInfo) :
    (ofConst file line endLine n ci).name = nameStr n := rfl

/-- A constant with no source range is not in the facts. -/
theorem ofGeneratedWith_written (file : List String) (refs : List Name) (n : Name)
    (ci : ConstantInfo) : (ofGeneratedWith file refs n ci).written = false := rfl

theorem ofImportedWith_written (refs : List Name) (n : Name) (ci : ConstantInfo) :
    (ofImportedWith refs n ci).written = false := rfl

theorem ofConstWith_written (file : List String) (line endLine : Nat) (refs : List Name)
    (n : Name) (ci : ConstantInfo) : (ofConstWith file line endLine refs n ci).written = true := rfl

end Mochi.Facts
