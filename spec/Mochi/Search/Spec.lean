import Mochi.Search.Lean
import Mochi.Impl.Cli

/-!
# Search: what the queries mean

C9 searches the change graph and facts derived from it, not paths. Every
query is specified here as a predicate on a `Source`, the part of the log
search reads:

* `changes`: every submitted change in log order, as its id, its provenance
  (`Meta`: agent and prompt hash) and the line ids it inserts;
* `files`: the clean files of the head, each line with its id.

Both are functions of the log: `Source.ofState` reads them off the state
`Cli.load` replays from the two repository files, so the index built from a
source is a function of the log (`Search/Proof.lean`, `index_eq_f_log`).

The predicates:

* `Produced src x c`: change `c` inserted line `x` (so `c.info` says which
  agent and which prompt produced it). Line ids are unique in a store built
  by `mochi`; when they are not, `firstProducer` (the first in log order) is
  the answer.
* `Matches q d`: name `q` refers to declaration `d` (`q` is a nonempty suffix
  of `d`'s qualified name, by components: `load` and `Cli.load` both refer to
  `Mochi.Impl.Cli.load`).
* `Uses src i j`: declaration `i` mentions a token that Lean's name
  resolution could take to declaration `j`'s name (`Resolves`: `j`'s name is
  the token under one of `i`'s scopes), `i ≠ j`. Syntactic: a local
  variable that shadows such a name counts as a use, and dot notation on
  terms is not seen.
* `DependsOn src i j`: `j` is reachable from `i` by `Uses` (what a proof
  depends on); `HasSorry d`: `d` mentions `sorry` (an obligation).

Declarations are numbered by their position in `src.decls`.
-/

namespace Mochi.Search

open Mochi.Impl

/-! ## The source -/

/-- The line ids a change inserts. -/
def insIds (c : Change repoRegistry) : List Nat :=
  c.edits.flatMap fun e => match e with
    | ⟨_ :: _, o⟩ => match Lines.Op.raw o with
      | .ins _ _ => [Lines.Op.id o]
      | .del _ => []
    | ⟨[], _⟩ => []

/-- What a change contributes to search. -/
structure ChangeRec where
  id : ChangeId
  info : Meta
  /-- The line ids it inserts. -/
  ins : List Nat

def ChangeRec.ofChange (c : Change repoRegistry) : ChangeRec := ⟨c.id, c.info, insIds c⟩

/-- A file of the head: its path and its lines, each with its id. -/
abbrev File := List String × List (Nat × Bytes)

structure Source where
  changes : List ChangeRec
  files : List File

/-- The clean files of a view (none if its tree is conflicted). -/
def headFiles (v : View) : List File :=
  let tops := (v.get treePath).asTree.ops
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t => (liveFiles tops t).filterMap fun (f, p) => (fileLines v f).map (p, ·)

/-- The changes of a loaded repository, in log order. -/
def changesOf (st : Cli.State) : List ChangeRec := st.store.repo.store.map ChangeRec.ofChange

/-- The source of a loaded repository at its head. -/
def Source.ofState (st : Cli.State) : Source := ⟨changesOf st, headFiles st.headView⟩

/-- The source at a landed change `i` instead of the head. -/
def Source.atChange (st : Cli.State) (i : ChangeId) : Source := ⟨changesOf st, headFiles (st.changeView i)⟩

/-- Every declaration of the source's Lean files. -/
def Source.decls (src : Source) : List Decl :=
  src.files.flatMap fun f => if isLeanPath f.1 then fileDecls f.1 f.2 else []

/-! ## Provenance -/

def Produced (src : Source) (x : Nat) (c : ChangeRec) : Prop := c ∈ src.changes ∧ x ∈ c.ins

/-- The first change in log order that inserted `x`. -/
def firstProducer (src : Source) (x : Nat) : Option ChangeRec := src.changes.find? (x ∈ ·.ins)

/-- No line id is inserted by two changes (true of a store built by `mochi`,
whose snapshots draw ids from `nextId`). -/
def UniqueIns (src : Source) : Prop :=
  ∀ c ∈ src.changes, ∀ c' ∈ src.changes, ∀ x, x ∈ c.ins → x ∈ c'.ins → c = c'

/-- The head file at `path`. -/
def fileAt (src : Source) (path : List String) : Option File := src.files.find? (·.1 == path)

/-! ## Declarations -/

/-- `t` refers to `n`: a nonempty suffix of it, by components. -/
def RefersTo (t n : Name) : Prop := t ≠ [] ∧ t <:+ n

instance (t n : Name) : Decidable (RefersTo t n) := by unfold RefersTo; infer_instance

def Matches (q : Name) (d : Decl) : Prop := RefersTo q d.name

instance (q : Name) (d : Decl) : Decidable (Matches q d) := by unfold Matches; infer_instance

/-- A token `t` written in `d` names `n` (Lean's resolution, `Decl.scopes`). -/
def Resolves (d : Decl) (t n : Name) : Prop := t ≠ [] ∧ ∃ p ∈ d.scopes, n = p ++ t

instance (d : Decl) (t n : Name) : Decidable (Resolves d t n) := by unfold Resolves; infer_instance

def Uses (src : Source) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ d e, src.decls[i]? = some d ∧ src.decls[j]? = some e ∧ ∃ t ∈ d.toks, Resolves d t e.name

def DependsOn (src : Source) : Nat → Nat → Prop := Relation.TransGen (Uses src)

def HasSorry (d : Decl) : Prop := ["sorry"] ∈ d.toks

instance (d : Decl) : Decidable (HasSorry d) := by unfold HasSorry; infer_instance

/-! ## Declarations across two states -/

/-- The line ids of the declarations `q` refers to. -/
def declIds (src : Source) (q : Name) : List Nat :=
  (src.decls.filter fun d => decide (Matches q d)).flatMap (·.ids)

/-- A line of `q` in `b` that is not a line of `q` in `a` (the text may be
the same: a line deleted and inserted again is a new line). -/
def Added (a b : Source) (q : Name) (x : Nat) : Prop := x ∈ declIds b q ∧ x ∉ declIds a q

end Mochi.Search
