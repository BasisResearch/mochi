import Mochi.Fields.Board
/-! `lake env lean --run ../tools/board_merge_run.lean BASE MAIN MINE OUT` (from spec/): the
typed board merge of three files (C15d, `Fields/Board.lean`). Prints `merged`, `conflict K…`
or `declined`, and writes the merged text to OUT. Used by `tools/board_merge_check.py --lean`. -/
open Mochi.Fields.Board
def main (args : List String) : IO UInt32 := do
  let [b, h, n, o] := args | IO.eprintln "usage: BASE MAIN MINE OUT"; return 2
  match boardMergeAText (← IO.FS.readFile b) (← IO.FS.readFile h) (← IO.FS.readFile n) with
  | .merged out => IO.FS.writeFile o (printBoard out); IO.println "merged"
  | .conflict ks => IO.println ("conflict " ++ " ".intercalate (ks.map fun k => "|".intercalate k))
  | .declined => IO.println "declined"
  return 0
