import Mochi.Hot.BootFlatGrowth

open Mochi Mochi.Lines Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

def sampleEnv : Env :=
  let raws : List Raw := [.ins .start .stop, .ins (.atom 0) .stop,
    .ins .start (.atom 0), .del 0, .del 1, .ins (.atom 1) (.atom 0),
    .del 5, .ins .stop .start]
  { ops := (raws.zipIdx).foldl (fun m (r, i) => m.insert i ⟨i, r, 1, i⟩) {} }

def schedules : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (schedules n).flatMap fun l => (List.range 9).map (· :: l)

def sameOrderMemo (a b : Option FL.OrdMemo) : Bool :=
  match a, b with
  | none, none => true
  | some a, some b => a.rev == b.rev && match a.state, b.state with
    | none, none => true
    | some a, some b => a.size == b.size && FL.sharedMapEq a.next b.next &&
        FL.sharedSetEq a.present b.present
    | _, _ => false
  | _, _ => false

def verify (E : Env) (revs : List (List Nat)) : Nat := Id.run do
  let mut old : Option FL.OrdMemo := none
  let mut graph : Option FL.GraphMemo := none
  let mut ranks : Option FL.RankMemo := none
  let mut chains : Option FL.GrowthMemo := none
  let mut errors := 0
  for rev in revs do
    let s := FL.apply E rev.reverse {}
    let extended := FL.cleanCachedGrowth E s old graph ranks chains
    let carried := extended.1
    let oldRanks := FL.cleanCachedRanks E s old graph ranks
    if carried.1.1 != oldRanks.1.1 then errors := errors+1
    let sameRank := match carried.2, oldRanks.2 with
      | none,none => true
      | some a,some b => FL.sameState a.state b.state && a.ord == b.ord && a.good == b.good &&
          FL.sharedSetEq a.verts b.verts && FL.sharedListEq a.edges b.edges
      | _,_ => false
    if !sameRank then errors := errors+1
    let result := carried.1
    let reference := FL.cleanCached E s old
    if result.1 != reference.1 || !sameOrderMemo result.2.1 reference.2 then errors := errors + 1
    if result.1 != (FL.flatten E s).isSome then errors := errors + 1
    if let some g := result.2.2 then
      if FL.classZombie g.classes != FL.zombie s then errors := errors + 1
      for x in [:10] do
        if g.classes.live.contains x != FL.alive s x then errors := errors + 1
        if g.classes.bad.contains x != FL.badAt s x then errors := errors + 1
      if let some ord := FL.order E s then
        if FL.classLive g.classes ord != FL.liveOf s ord then errors := errors + 1
    let edge : FEdge := (.start, .atom 999, 999, false)
    let corrupt := {s with inc := s.inc.insert 999 [edge]}
    let fallback := (FL.cleanCachedGrowth E corrupt old graph ranks chains).1.1
    if fallback.2.2.isSome then errors := errors + 1
    let reference := FL.cleanCached E corrupt old
    if fallback.1 != reference.1 || !sameOrderMemo fallback.2.1 reference.2 then errors := errors + 1
    let fake := {s with opsRev := rev}
    if (FL.cleanCachedGrowth E fake old graph ranks chains).1.1.1 != (FL.flatten E fake).isSome then
      errors := errors + 1
    old := result.2.1.or old
    graph := result.2.2.or graph
    ranks := carried.2.or ranks
    chains := extended.2.or chains
  return errors

def main : IO UInt32 := do
  let histories := schedules 4
  let chronological := [[], [0], [1, 0], [3, 1, 0], [4, 3, 1, 0],
    [2, 4, 3, 1, 0], [5, 2, 4, 3, 1, 0], [8, 5, 2, 4, 3, 1, 0], [], [7], [0, 7]]
  let mismatch := verify sampleEnv histories + verify sampleEnv chronological +
    verify {sampleEnv with ops := sampleEnv.ops.erase 1} histories +
    verify {sampleEnv with ops := sampleEnv.ops.insert 0 ⟨0, .del 99, 0, 0⟩} histories +
    verify {sampleEnv with ops := sampleEnv.ops.insert 8 ⟨42, .ins .start .stop, 1, 8⟩} histories
  IO.println s!"cases {4 * histories.length + chronological.length}, mismatches {mismatch}"
  return if mismatch = 0 then 0 else 1
