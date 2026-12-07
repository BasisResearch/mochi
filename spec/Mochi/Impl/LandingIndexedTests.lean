import Mochi.Impl.LandingIndexed
import Mochi.Impl.LandingTests

/-!
# Running the indexed engine

The scenarios of `LandingTests.lean` on the indexed engine, and the cost of
landing on a long linear history.
-/

namespace Mochi.Impl.Indexed.Tests

open Mochi.Impl.Tests Mochi.LeanFacts

abbrev IS := IState regBackend

def openG : CGate regBackend (fun _ _ => True) := CGate.top
def proofG : CGate regBackend (gate extractR pol) := CGate.facts extractR regFacts holds_facts pol

def irun (ops : List (IS → Except Err IS)) : Except Err IS :=
  ops.foldlM (fun s op => op s) IState.init

def ilog (r : Except Err IS) : List String :=
  match r with
  | .error e => lastOps (.error e)
  | .ok s => (List.range s.version).map fun k => match s.log[k]? with
    | none => "?"
    | some e => match e.op with
      | .init => "init"
      | .submit i => s!"submit {i}"
      | .land i fs => s!"land {i} {fs.map fun | .clean => "clean" | .stale => "stale" | .conflicted => "conflicted"}"
      | .restore k => s!"restore {k}"

-- Same flags as the list engine: stale, then conflicted.
#guard ilog (irun [(·.submit (ch 1 [] [] [(["a"], 1)])),
                   (·.submit (ch 2 [] [["a"]] [(["b"], 2)])),
                   (·.land openG 1 none), (·.land openG 2 none),
                   (·.submit (ch 3 [1] [["a"]] [(["a"], 3)])),
                   (·.land openG 3 none)]) ==
  ["init", "submit 1", "submit 2", "land 1 [clean]", "land 2 [stale]", "submit 3",
   "land 3 [conflicted]"]

-- A merge: 4 depends on 2 and 3, which both saw 1; reading `a` (written by 1) is fine.
#guard (ilog (irun [(·.submit (ch 1 [] [] [(["a"], 1)])), (·.land openG 1 none),
                   (·.submit (ch 2 [1] [] [(["b"], 2)])), (·.land openG 2 none),
                   (·.submit (ch 3 [1] [] [(["c"], 3)])), (·.land openG 3 none),
                   (·.submit (ch 4 [2, 3] [["a"], ["b"], ["c"]] [(["d"], 4)])),
                   (·.land openG 4 none)])).getLast? == some "land 4 [clean]"

-- Concurrent writers of `a` (1 and 2); 3 saw only 2, so it is stale, although
-- the last writer of `a` is in its past.
#guard (ilog (irun [(·.submit (ch 1 [] [] [(["a"], 1)])), (·.land openG 1 none),
                   (·.submit (ch 2 [] [] [(["a"], 1)])), (·.land openG 2 none),
                   (·.submit (ch 3 [2] [["a"]] [(["z"], 0)])), (·.land openG 3 none)])).getLast? ==
  some "land 3 [stale]"

-- CAS, missing dependency, undo of a landing, and the proof gate.
#guard ilog (irun [(·.submit (ch 1 [] [] [])), (·.land openG 1 (some 1))]) == ["casMismatch"]
#guard ilog (irun [(·.submit (ch 1 [7] [] [])), (·.land openG 1 none)]) == ["depMissing 7"]
#guard (match irun [(·.submit (ch 1 [] [] [(["a"], 1)])), (·.land openG 1 none),
                    (·.undo openG none)] with
  | .ok s => s.mainRev == [] | _ => false)
#guard ilog (irun [(·.submit (ch 1 [] [] [(["t"], 0)])), (·.land proofG 1 none),
                   (·.undo proofG none)]) == ["gateRefused"]

/-- Land changes `0..n-1`, each depending on the previous one and reading two
paths; return the cost of each landing. -/
def linearCosts (n : Nat) : List Nat :=
  let rec go : Nat → IS → List Nat → List Nat
    | 0, _, acc => acc.reverse
    | k + 1, s, acc =>
      let i := n - (k + 1)
      let c := ch i (if i = 0 then [] else [i - 1]) [["a"], ["b"]] [([toString (i % 4)], i % 3)]
      match s.submit c with
      | .error _ => acc.reverse
      | .ok s =>
        let r := s.landC openG i none
        match r.val with
        | .error _ => acc.reverse
        | .ok s' => go k s' (r.ops :: acc)
  go n IState.init []

-- Every landing after the first costs the same, whatever the history length.
#guard (linearCosts 300).length == 300 && ((linearCosts 300).drop 1).all (· == (linearCosts 300)[1]!)

end Mochi.Impl.Indexed.Tests
