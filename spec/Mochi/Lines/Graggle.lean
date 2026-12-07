import Mochi.Lines.Basic

/-!
# Graggles (Pijul's representation)

Vertices are lines plus the two sentinels. `ins u v` with id `c` adds edges
`u → c` and `c → v`, both labelled by the insert. A delete of `x` kills every
edge into `x` whose insert the deleter saw. A line is alive if all its
incoming edges are alive, dead if all are dead, and a *zombie* if mixed.

Clean: no zombie, and the live lines are strictly totally ordered by
reachability through any lines, dead ones included. The flattening lists
the live lines in that order.
-/

namespace Mochi.Lines

structure Edge where
  src : Anchor
  dst : Anchor
  creator : Op

def edges (ops : List Op) : List Edge :=
  ops.flatMap fun o => match o.raw with
    | .ins u v => [⟨u, .atom o.id, o⟩, ⟨.atom o.id, v, o⟩]
    | .del _ => []

def Edge.dead (ops : List Op) (e : Edge) : Bool :=
  match e.dst with
  | .atom x => ops.any fun q => q.raw == .del x && hb e.creator q
  | _ => false

def incoming (ops : List Op) (x : OpId) : List Edge :=
  (edges ops).filter (·.dst == .atom x)

def inserted (ops : List Op) : List OpId :=
  ops.filterMap fun o => match o.raw with | .ins _ _ => some o.id | .del _ => none

def alive (ops : List Op) (x : OpId) : Bool :=
  x ∈ inserted ops && (incoming ops x).all (fun e => !e.dead ops)

def graggleZombie (ops : List Op) : Bool :=
  (inserted ops).any fun x =>
    (incoming ops x).any (·.dead ops) && (incoming ops x).any (fun e => !e.dead ops)

/-- Reachability in the graggle, through any vertices. -/
inductive Reach (ops : List Op) : Anchor → Anchor → Prop
  | edge {e} : e ∈ edges ops → Reach ops e.src e.dst
  | trans {a b c} : Reach ops a b → Reach ops b c → Reach ops a c

/-- The graggle is clean and flattens to `d`. -/
def GraggleDenotes (ops : List Op) (d : Doc) : Prop :=
  graggleZombie ops = false ∧
  (∀ x, x ∈ d ↔ alive ops x = true) ∧ d.Nodup ∧
  d.Pairwise (fun a b => Reach ops (.atom a) (.atom b)) ∧
  (∀ x, alive ops x = true → ¬ Reach ops (.atom x) (.atom x))

/-- Executable reachability (for tests): breadth-first over at most `n` rounds. -/
def reachB (ops : List Op) (a b : Anchor) : Bool :=
  let es := edges ops
  let rec go : Nat → List Anchor → List Anchor
    | 0, seen => seen
    | n + 1, seen =>
      let nxt := es.filterMap fun e => if seen.contains e.src && !seen.contains e.dst then some e.dst else none
      if nxt.isEmpty then seen else go n (seen ++ nxt.eraseDups)
  let firstStep := es.filterMap fun e => if e.src == a then some e.dst else none
  (go (es.length + 1) firstStep).contains b

/-- Executable flattening (for tests): `none` on conflict. -/
def graggleFlatten (ops : List Op) : Option Doc :=
  if graggleZombie ops then none else
  let live := (inserted ops).filter (alive ops)
  let ok := live.all (fun a => !reachB ops (.atom a) (.atom a)) &&
    live.all (fun a => live.all fun b => a == b || (reachB ops (.atom a) (.atom b) != reachB ops (.atom b) (.atom a)))
  if !ok then none else
  some (live.mergeSort fun a b => reachB ops (.atom a) (.atom b))

end Mochi.Lines
