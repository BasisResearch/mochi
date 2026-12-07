import Mochi.Lines.Graggle

namespace Mochi.Lines.Tests
open Mochi.Lines

def i (id : Nat) (u v : Anchor) (past : List Nat) : Op := ⟨id, .ins u v, past⟩
def x (id : Nat) (t : Nat) (past : List Nat) : Op := ⟨id, .del t, past⟩
open Anchor

-- base: lines 0,1,2 in order
def base : List Op := [i 0 start stop [], i 1 (atom 0) stop [0], i 2 (atom 1) stop [0, 1]]

-- A deletes the block 1; B inserts before 1 (inside the deleted region): zombie conflict.
def zombieCase := base ++ [x 3 1 [0,1,2], i 4 (atom 0) (atom 1) [0,1,2]]
#guard graggleFlatten zombieCase == none
#guard decide ((specResults zombieCase).length ≥ 1)   -- serially explainable, but…
#guard zombie zombieCase == true                -- …a deletion conflict

-- A deletes line 1; B inserts right after 1 (end of the deleted block): clean, B's line kept.
def afterDeleted := base ++ [x 3 1 [0,1,2], i 4 (atom 1) (atom 2) [0,1,2]]
#guard graggleFlatten afterDeleted == some [0, 4, 2]
#guard specResults afterDeleted == [[0, 4, 2]]

-- Two concurrent inserts in the same gap: order conflict.
def sameGap := base ++ [i 3 (atom 0) (atom 1) [0,1,2], i 4 (atom 0) (atom 1) [0,1,2]]
#guard graggleFlatten sameGap == none
#guard (specResults sameGap).length == 2

-- Same, but one of them is then deleted by someone who saw it: clean.
def sameGapResolved := sameGap ++ [x 5 3 [0,1,2,3]]
#guard graggleFlatten sameGapResolved == some [0, 4, 1, 2]
#guard specResults sameGapResolved == [[0, 4, 1, 2]]

-- Concurrent inserts in different gaps: clean, both kept.
def diffGaps := base ++ [i 3 (atom 0) (atom 1) [0,1,2], i 4 (atom 1) (atom 2) [0,1,2]]
#guard graggleFlatten diffGaps == some [0, 3, 1, 4, 2]
#guard specResults diffGaps == [[0, 3, 1, 4, 2]]

-- Found by prove-exists (tools/exists_check.py, seed 2): a clean graggle that the
-- live-list spec could not explain. Base [0, 1]. A: insert 2 between 0 and 1,
-- delete 1, insert 4 between 0 and 2. B (saw only the base): delete 0, insert 6
-- after 1. With tombstones, 4 and 6 can be placed after their anchors died.
def crossedAnchors : List Op :=
  [i 0 start stop [], i 1 (atom 0) stop [0], i 2 (atom 0) (atom 1) [0, 1],
   x 3 1 [0, 1, 2], i 4 (atom 0) (atom 2) [0, 1, 2, 3],
   x 5 0 [0, 1], i 6 (atom 1) stop [0, 1, 5]]
#guard zombie crossedAnchors == false
#guard graggleFlatten crossedAnchors == some [4, 2, 6]
#guard specResults crossedAnchors == [[4, 2, 6]]
-- each author's view denotes exactly one document
#guard crossedAnchors.all fun o =>
  zombie (crossedAnchors.filter (o.past.contains ·.id)) == false &&
  (specResults (crossedAnchors.filter (o.past.contains ·.id))).length == 1

end Mochi.Lines.Tests
