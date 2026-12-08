import Mochi.Impl.LinesFlatten
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# Fast line snapshots

The list snapshots of `LinesSnap.lean` are the reference; this file is the
implementation the executable runs, with the same operations over indexed,
persistent structures. Each function is to be proved equal, under an
abstraction to the reference, to its reference counterpart, so every theorem
about the reference carries over.

**Implicit pasts.** An op does not carry its `past`. It records its change and
its position among that change's ops at its key. Its past is then determined:
every op at the key in the change's strict ancestors, plus the change's earlier
ops there (sorted, as `snapshot` builds it, see `sortIds`). `Env.hb` answers
happens-before with an ancestor-set lookup: the *reachability index* is, per
change, the persistent set of its strict ancestors.

**Persistent snapshots.** Sets and maps are `Std.TreeSet`/`Std.TreeMap` keyed
by naturals, sequences are reversed lists, so a snapshot made from its
parent's shares everything but what changed: a landing costs `O(Δ log n)`.
-/

namespace Mochi.Impl.Fast

open Mochi.Lines

instance : Inhabited Mochi.Lines.Raw := ⟨.del 0⟩

abbrev NSet := Std.TreeSet Nat
abbrev NMap (β : Type) := Std.TreeMap Nat β

/-- A line op without its past. -/
structure COp where
  id : Nat
  raw : Raw
  chg : Nat
  pos : Nat
  deriving Inhabited

/-- Every op by id, and every change's strict ancestors. -/
structure Env where
  ops : Std.HashMap Nat COp := {}
  anc : Std.HashMap Nat NSet := {}
  deriving Inhabited

namespace Env

variable (E : Env)

/-- `a` happened before `b` (both at the same key). -/
def hb (a b : COp) : Bool :=
  (a.chg == b.chg && a.pos < b.pos) || (E.anc.getD b.chg {}).contains a.chg

/-- The strict ancestors of a change with these deps. With one dep the
parent's set is shared (persistent insert), so a linear history costs
`O(log n)` per change instead of copying. -/
def ancOf (deps : List Nat) : NSet :=
  match deps with
  | [d] => (E.anc.getD d {}).insert d
  | _ => deps.foldl (fun s d => ((E.anc.getD d {}).foldl (fun s x => s.insert x) s).insert d) {}

/-- Register a change: its strict ancestors are its deps and theirs. -/
def addChange (c : Nat) (deps : List Nat) : Env :=
  { E with anc := E.anc.insert c (E.ancOf deps) }

/-- Register a change's ops at one key, in order. -/
def addOps (c : Nat) (ops : List (Nat × Raw)) : Env × List Nat :=
  let (m, _) := ops.foldl (fun (m, i) (id, raw) => (m.insert id (⟨id, raw, c, i⟩ : COp), i + 1)) (E.ops, 0)
  ({ E with ops := m }, ops.map (·.1))

end Env

/-- Anchors as naturals. -/
def aKey : Anchor → Nat
  | .start => 0
  | .stop => 1
  | .atom x => x + 2

/-- An edge: source, target, creator id, and whether it is the creator's
outgoing edge (each insert makes one incoming and one outgoing edge). -/
abbrev FEdge := Anchor × Anchor × Nat × Bool

def FEdge.creator (e : FEdge) : Nat := e.2.2.1

/-- An edge's key: its creator, and which of the creator's two edges it is. -/
def eKey (e : FEdge) : Nat := 2 * e.creator + (if e.2.2.2 then 1 else 0)

/-- A fast line snapshot. -/
structure FL where
  /-- op ids, newest first -/
  opsRev : List Nat := []
  has : NSet := {}
  verts : NSet := {}
  /-- edges, newest first -/
  edgesRev : List FEdge := []
  /-- incoming edges of each line -/
  inc : NMap (List FEdge) := {}
  /-- keys of dead edges -/
  dead : NSet := {}
  /-- deletes of each line -/
  dels : NMap (List Nat) := {}
  deriving Inhabited

namespace FL

def empty : FL := {}

def ops (s : FL) : List Nat := s.opsRev.reverse

def addEdge (s : FL) (e : FEdge) : FL :=
  let s := { s with edgesRev := e :: s.edgesRev }
  match e.2.1 with
  | .atom y => { s with inc := s.inc.insert y (e :: s.inc.getD y []) }
  | _ => s

/-- Deletes already present that saw the insert `o` kill its edge `e`. -/
def killIns (E : Env) (o : COp) (s : FL) (e : FEdge) : FL :=
  match e.2.1 with
  | .atom y => if (s.dels.getD y []).any (fun q => match E.ops[q]? with
      | some q => E.hb o q
      | none => false) then { s with dead := s.dead.insert (eKey e) } else s
  | _ => s

/-- Apply one op (the reference `LSnap.step`). -/
def step (E : Env) (o : COp) (s : FL) : FL :=
  let s := { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id }
  match o.raw with
  | .ins u v =>
    let e₁ : FEdge := (u, .atom o.id, o.id, false)
    let e₂ : FEdge := (.atom o.id, v, o.id, true)
    let s := addEdge (addEdge { s with verts := s.verts.insert o.id } e₁) e₂
    -- deletes already present that saw this insert kill its edges
    killIns E o (killIns E o s e₁) e₂
  | .del x =>
    let s := { s with dels := s.dels.insert x (o.id :: s.dels.getD x []) }
    let ks := (s.inc.getD x []).filter fun e => match E.ops[e.creator]? with
      | some c => E.hb c o
      | none => false
    { s with dead := ks.foldl (fun d e => d.insert (eKey e)) s.dead }

/-- Apply ops by id, skipping those present. -/
def apply (E : Env) (l : List Nat) (s : FL) : FL :=
  l.foldl (fun s i => if s.has.contains i then s else match E.ops[i]? with
    | some o => step E o s
    | none => s) s

def join (E : Env) (a b : FL) : FL := if b.opsRev.isEmpty then a else apply E b.ops a

/-! ## Reading the graph -/

def deadE (s : FL) (e : FEdge) : Bool := s.dead.contains (eKey e)

def incoming (s : FL) (x : Nat) : List FEdge := s.inc.getD x []

def alive (s : FL) (x : Nat) : Bool :=
  s.verts.contains x && (incoming s x).all fun e => !deadE s e

def zombie (s : FL) : Bool :=
  s.verts.toList.any fun x =>
    (incoming s x).any (deadE s) && (incoming s x).any fun e => !deadE s e

/-! ## Flattening

As `LinesS.flatten`: the serial run with the fixed placement gives the
candidate order (a linked list), the order must be a ranking, and consecutive
live lines must be connected through the lines between them. -/

/-- The state of the serial run: a linked list over anchor keys (`aKey`), the
lines present, and how many. -/
structure OrdSt where
  next : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert (aKey .start) (aKey .stop)
  present : Std.HashSet Nat := {}
  size : Nat := 0

def okUp (p : Std.HashSet Nat) : Anchor → Bool
  | .atom y => p.contains y
  | .start => true
  | .stop => false

def okDown (p : Std.HashSet Nat) : Anchor → Bool
  | .atom y => p.contains y
  | .stop => true
  | .start => false

/-- One op of the serial run: an insert goes right after its up-context. -/
def ordStep (E : Env) (st : OrdSt) (i : Nat) : Option OrdSt :=
  match E.ops[i]? with
  | none => none
  | some o =>
    match o.raw with
    | .ins u v =>
      if st.present.contains o.id then none else
      if !(okUp st.present u && okDown st.present v) then none else
      let n := st.next.getD (aKey u) (aKey .stop)
      some ⟨(st.next.insert (aKey u) (o.id + 2)).insert (o.id + 2) n, st.present.insert o.id, st.size + 1⟩
    | .del x => if st.present.contains x then some st else none

/-- Read the linked list from `cur`, for at most `fuel` steps. -/
def walk (next : Std.HashMap Nat Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, out => out
  | f + 1, cur, out =>
    if cur < 2 then out else walk next f (next.getD cur (aKey .stop)) (out.push (cur - 2))

/-- The serial run with the fixed placement; `none` where `placeRun` fails
or would place out of order (then the ranking check fails anyway). -/
def order (E : Env) (s : FL) : Option (Array Nat) :=
  match s.ops.foldlM (ordStep E) {} with
  | none => none
  | some st => some (walk st.next (st.size + 1) (st.next.getD (aKey .start) (aKey .stop)) #[])

/-- Each line's rank (its index in the order, from `i`). -/
def rankList : List Nat → Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | [], _, m => m
  | y :: l, i, m => rankList l (i + 1) (m.insert y i)

/-- The lines paired with their ranks, from `i`. -/
def withRank : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | y :: l, i => (y, i) :: withRank l (i + 1)

/-- `withRank` as a loop (`withRank_eq_withRankTR`). -/
def withRankTR (l : List Nat) (i : Nat) : List (Nat × Nat) := go l i #[]
where
  go : List Nat → Nat → Array (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => acc.toList
  | y :: l, i, acc => go l (i + 1) (acc.push (y, i))

theorem withRankTR_go : ∀ (l : List Nat) (i : Nat) (acc : Array (Nat × Nat)),
    withRankTR.go l i acc = acc.toList ++ withRank l i
  | [], _, acc => by simp [withRankTR.go, withRank]
  | y :: l, i, acc => by simp [withRankTR.go, withRank, withRankTR_go l (i + 1)]

@[csimp] theorem withRank_eq_withRankTR : @withRank = @withRankTR := by
  funext l i; simp [withRankTR, withRankTR_go]

def rankOf (r : Std.HashMap Nat Nat) (n : Nat) : Anchor → Option Nat
  | .start => some 0
  | .stop => some (n + 1)
  | .atom x => r[x]?

/-- Grow the set `R` of keys reachable from the start of the segment over
`n` lines of the order, from index `k`. -/
def segLoop (s : FL) (ord : Array Nat) : Nat → Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, R => R
  | n + 1, k, R =>
    let y := ord[k]!
    segLoop s ord n (k + 1)
      (if (s.incoming y).any (fun e => R.contains (aKey e.1)) then R.insert (aKey (.atom y)) else R)

/-- Consecutive live lines at ranks `ra < rb` are connected through the lines
ranked strictly between them. -/
def segReachF (s : FL) (ord : Array Nat) (ra rb : Nat) : Bool :=
  let R := segLoop s ord (rb - 1 - ra) ra (({} : Std.HashSet Nat).insert (aKey (.atom ord[ra - 1]!)))
  (s.incoming ord[rb - 1]!).any fun e => R.contains (aKey e.1)

def rankLt (rank : Std.HashMap Nat Nat) (n : Nat) (a b : Anchor) : Bool :=
  match rankOf rank n a, rankOf rank n b with
  | some i, some j => i < j
  | _, _ => false

/-- Every edge goes forward in the ranks (and the ranks are distinct). -/
def rankedOK (s : FL) (rank : Std.HashMap Nat Nat) (n : Nat) : Bool :=
  rank.size == n && s.edgesRev.all fun e => rankLt rank n e.1 e.2.1

/-- The live lines of the order, with their ranks. -/
def liveOf (s : FL) (ord : Array Nat) : Array (Nat × Nat) :=
  ((withRank ord.toList 1).filter fun p => alive s p.1).toArray

/-- Consecutive live lines are connected. -/
def chainF (s : FL) (ord : Array Nat) (live : Array (Nat × Nat)) : Bool :=
  (List.range (live.size - 1)).all fun k => segReachF s ord live[k]!.2 live[k + 1]!.2

def flatten (E : Env) (s : FL) : Option Doc :=
  if zombie s then none else
  match order E s with
  | none => none
  | some ord =>
    let rank := rankList ord.toList 1 {}
    let live := liveOf s ord
    if rankedOK s rank ord.size && (s.verts.toList.all fun x => rank.contains x) && chainF s ord live
    then some (live.map (·.1)).toList else none

end FL
end Mochi.Impl.Fast
