/-!
# Fields: operations, the serial specification, and the view

The kind behind the typed merges of `lean-toolchain` and `lake-manifest.json`
(C15c, `docs/proof-plan-fields.md`). A **field op** assigns one field: `set k v`
is `val = some v`, removing the field is `val = none`. As in `Lines.Op`, every
op records `past`, the ids its author had seen, so `a` happened before `b` iff
`a.id ∈ b.past`.

A document is a total function `Key → Option Val`, so two documents are equal
exactly when they agree at every key and no canonical-form reasoning is needed.
`step` is total and deterministic — a field assignment needs no context to
apply, unlike a line insert, which must land between its neighbours — so the
only nondeterminism in a merge is the order of *concurrent writes to the same
key*. That is what makes a conflict belong to one field.

The **view** of a set of ops is the set itself; `live`, `value` and `Conflict`
are derived from it, so the view is order-blind by construction (F1) and the
merge of two views is their union (F8). An op is *overwritten* when an op on
the same key saw it — the field analogue of a line's dead edge.

Brute-force evidence: `tools/fields_check.py`.
-/

namespace Mochi.Fields

/-- A field key: a path into the document, e.g. `["packages", "batteries", "rev"]`. -/
abbrev Key := List String

/-- A leaf scalar, printed canonically (`"abc"`, `null`, `false`, `12`). -/
abbrev Val := String

/-- One field assignment. `val = none` removes the field. `id` and `past` are
plain `Nat`s rather than an alias, because `omega` does not see through a
reducible abbreviation. -/
structure Op where
  id : Nat
  key : Key
  val : Option Val
  past : List Nat
  deriving DecidableEq, Repr

/-- `a` happened before `b`. -/
def hb (a b : Op) : Bool := b.past.contains a.id

/-- A document: every key's value, or `none`. -/
abbrev Doc := Key → Option Val

def emptyDoc : Doc := fun _ => none

/-! ## Sequential semantics -/

def step (o : Op) (d : Doc) : Doc := fun k => if k = o.key then o.val else d k

def run : List Op → Doc → Doc
  | [], d => d
  | o :: l, d => run l (step o d)

/-- A schedule respects happens-before: nothing after an op was seen by it. -/
def respects : List Op → Bool
  | [] => true
  | o :: l => l.all (fun p => !hb p o) && respects l

/-! ## The specification -/

/-- `ops` can produce `d`: some hb-respecting schedule runs to it. -/
def Exec (ops : List Op) (d : Doc) : Prop :=
  ∃ l, l.Perm ops ∧ respects l = true ∧ run l emptyDoc = d

/-- The spec: every serial explanation agrees on `d`. There is no second
conflict class (no analogue of a line zombie), because a field assignment is
applicable on every document. -/
def SpecDenotes (ops : List Op) (d : Doc) : Prop :=
  Exec ops d ∧ ∀ d', Exec ops d' → d' = d

/-! ## The view -/

/-- The view of a set of field ops: which ops there are. -/
def View := Op → Prop

namespace View

variable (g : View)

/-- `o` is in the set and writes `k`. -/
def writer (k : Key) (o : Op) : Prop := g o ∧ o.key = k

/-- `o`'s assignment was replaced: an op on the same key saw it. -/
def Overwritten (o : Op) : Prop := ∃ q, g q ∧ q.key = o.key ∧ o.id ∈ q.past

/-- A live writer of `k`: nothing on `k` saw it. -/
def live (k : Key) (o : Op) : Prop := g.writer k o ∧ ¬ g.Overwritten o

def value (k : Key) (v : Val) : Prop := ∃ o, g.live k o ∧ o.val = some v

/-- A field conflicts when two live writers of it disagree. Two live writers
that *agree* are not a conflict: that is why two agents bumping the same
dependency to the same revision merge cleanly. -/
def Conflict (k : Key) : Prop := ∃ o₁ o₂, g.live k o₁ ∧ g.live k o₂ ∧ o₁.val ≠ o₂.val

/-- The view is conflict-free and holds exactly `d`. -/
def Denotes (d : Doc) : Prop :=
  (∀ k, ¬ g.Conflict k) ∧ ∀ k v, d k = some v ↔ g.value k v

def Clean : Prop := ∃ d, g.Denotes d

/-- T4: an op is visible as the live value of its field, or superseded by a
writer of that field that saw it. The content of "no silent loss" is
`clean_applies` in `Main.lean`; this is the interface's law. -/
def Reflected (o : Op) : Prop :=
  g.live o.key o ∨ ∃ q, g.writer o.key q ∧ o.id ∈ q.past

end View

/-- The view of a list of ops. -/
def render (ops : List Op) : View := fun o => o ∈ ops

/-! ## Executable forms

What an implementation computes: the live ops at a key, the conflicted keys,
and the document. Bridged to the view in `Main.lean` (`live_iff`,
`conflict_iff`, `docOf_denotes`). -/

def overwrittenB (ops : List Op) (o : Op) : Bool :=
  ops.any fun q => q.key == o.key && q.past.contains o.id

def liveAt (ops : List Op) (k : Key) : List Op :=
  ops.filter fun o => o.key == k && !overwrittenB ops o

/-- The live values of a field: one entry when it agrees, the sides when it
conflicts (what `mochi land` reports). -/
def valuesAt (ops : List Op) (k : Key) : List (Option Val) :=
  ((liveAt ops k).map (·.val)).eraseDups

/-- A field conflicts when some live writer disagrees with the first one; all
live writers agreeing with one of them is all of them agreeing. -/
def conflictAtB (ops : List Op) (k : Key) : Bool :=
  match liveAt ops k with
  | [] => false
  | o :: l => l.any fun q => !(q.val == o.val)

/-- The keys `ops` writes, once each. -/
def keysOf (ops : List Op) : List Key := (ops.map (·.key)).eraseDups

/-- The conflicted fields: what `mochi land` reports for a typed path. -/
def conflictKeys (ops : List Op) : List Key := (keysOf ops).filter (conflictAtB ops)

def cleanB (ops : List Op) : Bool := conflictKeys ops == []

/-- The document of a set of ops: each key's live value. On a conflicted key
this picks one side; `docOf_denotes` only speaks about clean views. -/
def docOf (ops : List Op) : Doc := fun k =>
  match liveAt ops k with
  | [] => none
  | o :: _ => o.val

/-! ## Executable serial explanations (for tests)

`perms` enumerates orderings, as `Lines.perms` does; `specValuesAt` lists every
value a serial explanation gives a key. Untrusted: `perms_perm` proves each
listing is a permutation, so two entries witness a real conflict; completeness
is what `tools/fields_check.py` checks. -/

def perms : List Op → List (List Op)
  | [] => [[]]
  | o :: l => (perms l).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ o :: p.drop k

/-- Every value a serial explanation gives `k`. -/
def specValuesAt (ops : List Op) (k : Key) : List (Option Val) :=
  (((perms ops).filter respects).map fun l => run l emptyDoc k).eraseDups

/-! ## Well-formed histories

Built one op at a time: a fresh id, a past among the ops that exist, and
`past` downward closed — the condition that makes a transitive sighting a
direct one, which is what `live` relies on. `Lines.Hist` additionally asks
that the author's view was clean and the op applicable; a field assignment
needs neither. -/

inductive Hist : List Op → Prop
  | nil : Hist []
  | snoc {ops : List Op} {o : Op} :
      Hist ops →
      o.id ∉ ops.map (·.id) →
      (∀ i ∈ o.past, i ∈ ops.map (·.id)) →
      (∀ p ∈ ops, p.id ∈ o.past → ∀ i ∈ p.past, i ∈ o.past) →
      Hist (ops ++ [o])

end Mochi.Fields
