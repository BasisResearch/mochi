import Mochi.Hot.DeclLinesCached
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent
open DeclLinesCached

def main : IO Unit := do
  let mut cases := 0
  for seed in [:1600] do
    let read (f : Nat) : Option Lines := if (seed+f)%4 == 0 then none else
      some ((List.range ((seed+f)%9)).map fun i => (i%4, (toString (seed+f+i)).toUTF8.toList))
    let fs := (List.range (seed%19)).map fun i => ((i+seed)%7, [toString ((i*3+seed)%5)])
    let tab := table read fs
    for q in List.range 7 do
      let p := [toString q]
      let got := (lookup tab p).map (fun m => (List.range 8).map (fun i => m[i]?))
      let expected := (fs.findSome? fun (f,r) => if r == p then read f else none).map
        (fun ls => (List.range 8).map fun i => ls.lookup i)
      unless got == expected do throw (IO.userError s!"path mismatch {seed}/{q}")
      cases := cases+1
    let texts := ["", "x", ":", "=", ":=", "x:=y", "::=", "a:b=c"]
    let ls := (List.range (seed%17)).map fun i =>
      ((i+seed)%8, (texts[(seed+i)%texts.length]!).toUTF8.toList)
    let ids := (List.range (seed%13)).map fun i => (seed+i*3)%11
    let d : Search.Decl := ⟨["t"], "theorem", ["A.lean"], 1, ids, [], [], []⟩
    unless stmt (firstMap ls) d == stmtIds ls d do
      throw (IO.userError s!"statement mismatch {seed}")
    cases := cases+1
  IO.println s!"cases {cases}; mismatches 0"
