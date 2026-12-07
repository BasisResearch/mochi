/-!
# Lines: operations and histories

A line is named by the id of the operation that inserted it. `ins up down`
inserts a new line; its author saw `up` immediately followed by `down`
(Pijul's up- and down-context). `del x` deletes line `x`. Every operation
records `past`, the ids of the operations its author had seen: `a`
happened before `b` iff `a.id ∈ b.past`.
-/

namespace Mochi.Lines

abbrev OpId := Nat

inductive Anchor where
  | start
  | atom (a : OpId)
  | stop
  deriving DecidableEq, Repr

inductive Raw where
  | ins (up down : Anchor)
  | del (x : OpId)
  deriving DecidableEq, Repr

structure Op where
  id : OpId
  raw : Raw
  past : List OpId
  deriving DecidableEq, Repr

/-- `a` happened before `b`. -/
def hb (a b : Op) : Bool := b.past.contains a.id

/-- The live document: line ids in order. -/
abbrev Doc := List OpId

/-- The document between its sentinels. -/
def full (d : Doc) : List Anchor := .start :: d.map .atom ++ [.stop]

/-- Insert `c` at index `k`. -/
def insertAt {α} (c : α) : Nat → List α → List α
  | 0, d => c :: d
  | _ + 1, [] => [c]
  | k + 1, x :: d => x :: insertAt c k d

/-- The sequential state keeps deleted lines as *tombstones* (`false`), so an
insert can still be placed relative to a line that was deleted in the meantime
(as in Pijul and RGA). The document is the live projection. -/
abbrev State := List (OpId × Bool)

def State.ids (s : State) : List OpId := s.map (·.1)

def State.live (s : State) : Doc := s.filterMap fun p => if p.2 then some p.1 else none

/-- The state between its sentinels. -/
def State.full (s : State) : List Anchor := .start :: s.ids.map .atom ++ [.stop]

/-- Where an op may take a state: an insert may land anywhere strictly between
its up and down context (both present, live or tombstone, up first); a delete
marks the line dead (a no-op if it is already dead). -/
def step (o : Op) (s : State) : List State :=
  match o.raw with
  | .ins u v =>
    if s.ids.contains o.id then [] else
    match s.full.idxOf? u, s.full.idxOf? v with
    | some i, some j => if i < j then (List.range (j - i)).map (fun k => insertAt (o.id, true) (i + k) s) else []
    | _, _ => []
  | .del x => if s.ids.contains x then [s.map fun p => (p.1, p.2 && p.1 != x)] else []

/-- All states reachable by running `l` in order from `s`. -/
def runs : List Op → State → List State
  | [], s => [s]
  | o :: l, s => (step o s).flatMap (runs l)

/-- A schedule respects happens-before. -/
def respects : List Op → Bool
  | [] => true
  | o :: l => l.all (fun p => !hb p o) && respects l

def perms : List Op → List (List Op)
  | [] => [[]]
  | o :: l => (perms l).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ o :: p.drop k

/-- Pijul's deletion conflict: a delete of `x` and an insert just before `x`
(down-context `x`) that no delete of `x` saw. -/
def zombie (ops : List Op) : Bool :=
  ops.any fun o => match o.raw with
    | .del x => ops.any fun p => match p.raw with
      | .ins _ (.atom y) => y == x && !hb p o &&
          !(ops.any fun q => q.raw == .del x && hb p q)
      | _ => false
    | _ => false

/-! ## The specification -/

/-- `ops` can produce `d`: some hb-respecting schedule and placement. -/
def Exec (ops : List Op) (d : Doc) : Prop :=
  ∃ l, l.Perm ops ∧ respects l = true ∧ ∃ s ∈ runs l [], s.live = d

/-- The spec: no deletion conflict, and every serial explanation agrees on `d`. -/
def SpecDenotes (ops : List Op) (d : Doc) : Prop :=
  zombie ops = false ∧ Exec ops d ∧ ∀ d', Exec ops d' → d' = d

/-- Executable version, for tests. -/
def specResults (ops : List Op) : List Doc :=
  ((perms ops).filter respects).flatMap (fun l => (runs l []).map State.live) |>.eraseDups

/-! ## Well-formed histories

A history is built one op at a time. Each new op names a past that is a
downward-closed set of existing ops, its author's view of that past is clean
(the spec denotes a document), and the op makes sense on that document. -/

def ValidOn (o : Op) (d : Doc) : Prop :=
  match o.raw with
  | .ins u v => ∃ i, (full d)[i]? = some u ∧ (full d)[i + 1]? = some v
  | .del x => x ∈ d

inductive Hist : List Op → Prop
  | nil : Hist []
  | snoc {ops : List Op} {o : Op} {d : Doc} :
      Hist ops →
      o.id ∉ ops.map (·.id) →
      (∀ i ∈ o.past, i ∈ ops.map (·.id)) →
      (∀ p ∈ ops, p.id ∈ o.past → ∀ i ∈ p.past, i ∈ o.past) →
      SpecDenotes (ops.filter (fun p => o.past.contains p.id)) d →
      ValidOn o d →
      Hist (ops ++ [o])

end Mochi.Lines
