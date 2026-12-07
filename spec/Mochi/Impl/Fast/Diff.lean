import Mochi.Impl.WorkspaceDefs
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Fast line diff

`diffLines` (reference, `WorkspaceDefs.lean`) with linear-time pieces:
`validPairs` checks consecutive pairs only (strict order is transitive),
`keepMap` and the next-kept-line lookups are arrays built in one pass, the
kept set is a hash set, and the new document is an array. Ops come out
without their pasts (`(id, raw)`); the past of the `k`-th op is the base plus
the first `k` ids, as in the reference (`Fast.Env.expand`).

Proved (`Fast/Proof/DiffEq.lean`, `diffLinesF_eq`): `diffLinesF old new next` is the reference result with
pasts dropped, and its pasts are as described (`diffLines_pasts`).
-/

namespace Mochi.Impl.Fast

open Mochi.Lines

/-- `validPairs` in linear time: each pair in range and matching, and each
consecutive pair strictly increasing in both coordinates. -/
def validPairsF (a b : Array Bytes) : List (Nat × Nat) → Bool
  | [] => true
  | (i, j) :: rest =>
    (match a[i]?, b[j]? with
      | some x, some y => x == y
      | _, _ => false) &&
    (match rest with
      | (i', j') :: _ => i < i' && j < j'
      | [] => true) &&
    validPairsF a b rest

/-- One step of `keepMapF`: record pair `(i, j)` unless `j` is taken. -/
def keepStep (old : Array OpId) (n : Nat) (km : Array (Option OpId)) (p : Nat × Nat) :
    Array (Option OpId) :=
  if p.2 < n && km[p.2]! = none then km.set! p.2 old[p.1]? else km

/-- `keepMap` in one pass. -/
def keepMapF (pairs : List (Nat × Nat)) (old : Array OpId) (n : Nat) : Array (Option OpId) :=
  pairs.foldl (keepStep old n) (Array.replicate n none)

/-- One step of `nextKeptF`, from the right. -/
def nextStep (x : Option OpId) (acc : List (Option OpId)) : List (Option OpId) :=
  (match x with
    | some z => some z
    | none => acc.head?.join) :: acc

/-- `nextKept[j]`: the first kept line at or after `j`. -/
def nextKeptF (km : Array (Option OpId)) : Array (Option OpId) :=
  (km.foldr nextStep []).toArray

/-- One step of building the kept set: add the old line of pair `p`. -/
def keptStep (ids : Array OpId) (s : Std.HashSet OpId) (p : Nat × Nat) : Std.HashSet OpId :=
  match ids[p.1]? with
  | some x => s.insert x
  | none => s

/-- The delete loop: a delete for each id not kept. -/
def delLoopF (kept : Std.HashSet OpId) : List OpId → Array (Nat × Raw) → Nat → Array (Nat × Raw) × Nat
  | [], ops, n => (ops, n)
  | x :: xs, ops, n =>
    if kept.contains x then delLoopF kept xs ops n
    else delLoopF kept xs (ops.push (n, .del x)) (n + 1)

/-- The insert loop over the new lines `j, j+1, ...`: kept lines move `last`,
the others become inserts after `last` and before the next kept line. -/
def insLoopF (km nk : Array (Option OpId)) : Nat → List Bytes → Option OpId →
    Array (Nat × Raw) → Array (Nat × Bytes) → Nat → Array (Nat × Raw) × Array (Nat × Bytes) × Nat
  | _, [], _, ops, texts, n => (ops, texts, n)
  | j, y :: ys, last, ops, texts, n =>
    match km[j]! with
    | some x => insLoopF km nk (j + 1) ys (some x) ops texts n
    | none =>
      let up : Anchor := match last with | some z => .atom z | none => .start
      let down : Anchor := match nk[j + 1]? with
        | some (some z) => .atom z
        | _ => .stop
      insLoopF km nk (j + 1) ys (some n) (ops.push (n, .ins up down)) (texts.push (n, y)) (n + 1)

/-- The diff ops (without pasts), the texts of inserted lines, the next id. -/
def diffLinesF (old : List (OpId × Bytes)) (new : List Bytes) (next : Nat) :
    Array (Nat × Raw) × Array (Nat × Bytes) × Nat :=
  let a := old.map (·.2)
  let p := lcsPairs a new
  let aA := a.toArray
  let nA := new.toArray
  let pairs := if validPairsF aA nA p then p else []
  let idsL := old.map (·.1)
  let ids := idsL.toArray
  let km := keepMapF pairs ids new.length
  let nk := nextKeptF km
  let kept : Std.HashSet OpId := pairs.foldl (keptStep ids) {}
  let (ops, n) := delLoopF kept idsL #[] next
  insLoopF km nk 0 new none ops #[] n

end Mochi.Impl.Fast
