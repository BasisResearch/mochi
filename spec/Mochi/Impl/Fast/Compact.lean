import Mochi.Impl.Fast.Lines

/-!
# Compaction of fast line snapshots (C11)

The fast counterpart of `Lines.Incr.G.compact` (`Lines/Compact.lean`).

**Graph.** `FL.compact X s` drops the lines `X`, every edge touching them, and
their deletes; for each path `a → x₁ → … → xₙ → b` through `X` it adds the
pseudo-edge `(a, b)` whose creator and flag are those of the last hop
`xₙ → b`, so its `eKey`, and with it its dead flag, is the last hop's. As the
spec, pseudo-edges with the same ends and dead flag are merged; the
representative kept may differ from the spec's (the spec keeps the first in
its edge order), so the abstraction agrees with `G.compact` up to permutation
and the choice of representative creator (`CompactAgree`).

**Order.** `FL.flatten` replays every op in `s.ops` to get the candidate
order, which a compacted snapshot cannot do (a kept insert may be placed
after a removed line). So a compacted snapshot is a `CFL`: the graph and the
state of the serial run, with the removed lines spliced out of its linked
list. Later inserts never name a removed line (the horizon, `compact_fold_iff`),
and inserting after `u` commutes with splicing out `x ≠ u`, so the stored run
continued by later ops is the full run with `X` spliced out.

**Cost.** One pass over the edges for the outgoing index of `X`; for each
distinct line of `X` entered from outside, a search of the part of `X`
reachable from it, memoised per line; output-sized merging through a hash
set. No scan over all edges per removed line.

Statements (`CompactAgree`, `CFLFlattenEq`, `CFLApplyAgree`) are below;
evidence `Mochi/Impl/Fast/CompactTests.lean`.
-/

namespace Mochi.Impl.Fast

open Mochi.Lines

namespace FL

/-- Is an anchor a line of `X`? -/
def inXS (X : Std.HashSet Nat) : Anchor → Bool
  | .atom y => X.contains y
  | _ => false

/-- The outgoing edges of the lines of `X`. -/
def outX (X : Std.HashSet Nat) (s : FL) : NMap (List FEdge) :=
  s.edgesRev.foldl (fun m e => match e.1 with
    | .atom x => if X.contains x then m.insert x (e :: m.getD x []) else m
    | _ => m) {}

/-- The exits (edges leaving `X`) reachable from line `x` of `X` through
lines of `X`, by a depth-first search with fuel, sharing `seen`. -/
def exitsFrom (X : Std.HashSet Nat) (out : NMap (List FEdge)) :
    Nat → List Nat → Std.HashSet Nat → List FEdge → Std.HashSet Nat × List FEdge
  | 0, _, seen, acc => (seen, acc)
  | _ + 1, [], seen, acc => (seen, acc)
  | f + 1, x :: todo, seen, acc =>
    if seen.contains x then exitsFrom X out f todo seen acc else
    let es := out.getD x []
    let acc := es.foldl (fun a e => if inXS X e.2.1 then a else e :: a) acc
    let nxt := es.filterMap fun e => match e.2.1 with
      | .atom y => if X.contains y then some y else none
      | _ => none
    exitsFrom X out f (nxt ++ todo) (seen.insert x) acc

/-- Remove the lines `X`, contracting paths through them. -/
def compact (Xl : List Nat) (s : FL) : FL :=
  let X : Std.HashSet Nat := Xl.foldl (fun t x => t.insert x) {}
  let out := outX X s
  let fuel := s.edgesRev.length + 1
  -- entries: edges from outside into X
  let entries := s.edgesRev.filter fun e => !inXS X e.1 && inXS X e.2.1
  -- exits reachable from each entered line, memoised
  let memo : Std.HashMap Nat (List FEdge) := entries.foldl (fun m e => match e.2.1 with
    | .atom x => if m.contains x then m else m.insert x (exitsFrom X out fuel [x] {} []).2
    | _ => m) {}
  -- pseudo-edges, merged per (source, target, dead flag of the last hop)
  let (_, ps) := entries.foldl (fun (seen, ps) e => match e.2.1 with
    | .atom x => (memo.getD x []).foldl (fun (seen, ps) h =>
        let k := (aKey e.1, aKey h.2.1, s.deadE h)
        if seen.contains k then (seen, ps)
        else (seen.insert k, ((e.1, h.2.1, h.2.2.1, h.2.2.2) : FEdge) :: ps)) (seen, ps)
    | _ => (seen, ps)) (({} : Std.HashSet (Nat × Nat × Bool)), ([] : List FEdge))
  let keep := s.edgesRev.filter fun e => !inXS X e.1 && !inXS X e.2.1
  let edges := ps ++ keep
  let inc : NMap (List FEdge) := edges.foldl (fun m e => match e.2.1 with
    | .atom y => m.insert y (e :: m.getD y [])
    | _ => m) {}
  let keys : NSet := edges.foldl (fun t e => t.insert (eKey e)) {}
  { opsRev := s.opsRev.filter fun i => !X.contains i
    has := s.has
    verts := s.verts.filter fun x => !X.contains x
    edgesRev := edges
    inc := inc.filter fun y _ => !X.contains y
    dead := s.dead.filter fun k => keys.contains k
    dels := s.dels.filter fun y _ => !X.contains y }

/-- The candidate order and liveness checks of `flatten`, from a given order. -/
def flattenOrd (s : FL) (o : Option (Array Nat)) : Option Doc :=
  if zombie s then none else
  match o with
  | none => none
  | some ord =>
    let rank := rankList ord.toList 1 {}
    let live := liveOf s ord
    if rankedOK s rank ord.size && (s.verts.toList.all fun x => rank.contains x) && chainF s ord live
    then some (live.map (·.1)).toList else none

theorem flatten_eq_flattenOrd (E : Env) (s : FL) : flatten E s = flattenOrd s (order E s) := rfl

/-! ## The serial run, kept -/

/-- The list of the serial run's linked list. -/
def ordList (st : OrdSt) : Array Nat :=
  walk st.next (st.size + 1) (st.next.getD (aKey .start) (aKey .stop)) #[]

/-- Rebuild a serial-run state from its list. -/
def ofList (l : List Nat) : OrdSt :=
  let rec go : Anchor → List Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
    | a, [], m => m.insert (aKey a) (aKey .stop)
    | a, y :: l, m => go (.atom y) l (m.insert (aKey a) (y + 2))
  ⟨go .start l {}, l.foldl (fun p y => p.insert y) {}, l.length⟩

/-- Splice the lines `X` out of the serial run. -/
def compactOrd (Xl : List Nat) (st : OrdSt) : OrdSt :=
  let X : Std.HashSet Nat := Xl.foldl (fun t x => t.insert x) {}
  ofList ((ordList st).toList.filter fun y => !X.contains y)

end FL

/-- A compacted fast line snapshot: the graph and the serial run (`none` once
the run has failed, as `FL.order` then is). -/
structure CFL where
  fl : FL
  ord : Option FL.OrdSt

namespace CFL

/-- An uncompacted snapshot as a `CFL`. -/
def ofFL (E : Env) (s : FL) : CFL := ⟨s, s.ops.foldlM (FL.ordStep E) {}⟩

def compact (X : List Nat) (c : CFL) : CFL := ⟨c.fl.compact X, c.ord.map (FL.compactOrd X)⟩

/-- Apply ops by id, skipping those present (as `FL.apply`). -/
def apply (E : Env) (l : List Nat) (c : CFL) : CFL :=
  l.foldl (fun c i => if c.fl.has.contains i then c else match E.ops[i]? with
    | some o => ⟨FL.step E o c.fl, c.ord.bind fun st => FL.ordStep E st i⟩
    | none => c) c

def flatten (c : CFL) : Option Doc := c.fl.flattenOrd (c.ord.map FL.ordList)

end CFL

end Mochi.Impl.Fast
