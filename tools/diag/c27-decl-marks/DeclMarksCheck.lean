import DeclMarksBaseline
import Mochi.Hot.DeclMarks
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def main : IO Unit := do
  let bodies : List ByteArray := ([[], [58], [61], [58,61], [0,255,58,61,0], [58,0,61], [58,58,61], [255,254], [10,13,58,61]] : List (List UInt8)).map List.toByteArray
  let idss : List (List Nat) := [[], [0], [1], [9], [0,1], [1,0], [0,0,1], [9,1,9], [2,0,1,2]]
  let mut count := 0
  for a in bodies do
    for b in bodies do
      for ids in idss do
        for ls in [[], [(0,a)], [(0,a),(0,b)], [(0,a),(1,b)], [(1,a),(0,b),(1,b)]] do
          let d : Search.Decl := ⟨[], "theorem", ["A.lean"], 1, ids, [], [], []⟩
          let want := stmtIds (ls.map BA.entL) d
          let got := DeclMarks.stmt (DeclMarks.marks (ls.map BA.entL)) d
          count := count + 1
          unless got == want do throw (IO.userError s!"statement case {count}")
          let read (f : Nat) := if f == 0 then none else if f == 1 then some ls else some [(0,b)]
          for fs in [[], [(0,["A.lean"])], [(0,["A.lean"]),(1,["A.lean"])], [(1,["A.lean"]),(2,["A.lean"])], [(1,["B.lean"]),(2,["A.lean"])], [(0,["raw.bin"]),(1,["raw.bin"]),(2,["raw.bin"])]] do
            let cache := DeclMarks.table (DeclMarks.rows (fun f => (read f).map (List.map BA.entL)) fs)
            for path in [["A.lean"], ["B.lean"], [], ["missing"], ["raw.bin"]] do
              let original := ((fs.findSome? fun (f,q) => if q == path then (read f).map (List.map BA.entL) else none).getD [])
              let got := DeclMarks.stmt ((DeclMarks.lookup cache path).getD {}) d
              count := count + 1
              unless got == stmtIds original d do throw (IO.userError s!"path case {count}")
  IO.println s!"cases {count}; mismatches 0"
