import Mochi.Hot.BootFlatLinear

open Mochi Mochi.Lines Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

def sampleEnv : Env :=
  let raws : List Raw := [.ins .start .stop, .ins (.atom 0) .stop,
    .ins .start (.atom 0), .del 0, .del 1, .ins (.atom 1) (.atom 0),
    .del 5, .ins .stop .start]
  { ops := (raws.zipIdx).foldl (fun m (r, i) => m.insert i ⟨i, r, 1, i⟩) {} }

def schedules : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (schedules n).flatMap fun l => (List.range 9).map (· :: l)

def verify (E : Env) (revs : List (List Nat)) : Nat := Id.run do
  let mut old : Option FL.OrdMemo := none
  let mut errors := 0
  for rev in revs do
    let s : FL := FL.apply E rev.reverse {}
    let result := FL.flattenCached E s old
    if result.1 != FL.flatten E s then errors := errors + 1
    if (FL.cleanCached E s old).1 != (FL.flatten E s).isSome then errors := errors + 1
    let fake : FL := { s with opsRev := rev }
    -- Deliberately malformed/repeated/missing IDs exercise failures and rebuilds.
    if (FL.flattenCached E fake old).1 != FL.flatten E fake then errors := errors + 1
    if (FL.cleanCached E fake old).1 != (FL.flatten E fake).isSome then errors := errors + 1
    old := result.2.or old
  return errors

def main : IO UInt32 := do
  let histories := schedules 4
  let cases := histories.length
  let chronological := [[], [0], [1, 0], [3, 1, 0], [4, 3, 1, 0],
    [2, 4, 3, 1, 0], [5, 2, 4, 3, 1, 0], [8, 5, 2, 4, 3, 1, 0], [], [7], [0, 7]]
  let mismatch := verify sampleEnv histories + verify sampleEnv chronological +
    verify {sampleEnv with ops := sampleEnv.ops.erase 1} histories +
    verify {sampleEnv with ops := sampleEnv.ops.insert 0 ⟨0, .del 99, 0, 0⟩} histories
  IO.println s!"cases {3 * cases + chronological.length}, comparisons {4 * (3 * cases + chronological.length)}, mismatches {mismatch}"
  return if mismatch = 0 then 0 else 1
