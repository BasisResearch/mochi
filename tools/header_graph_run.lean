import Mochi.Impl.Agent.HeaderGraph
/-! `lake env lean --run ../tools/header_graph_run.lean WS` (from spec/): print the import
graph `mochi land` reads from WS's headers when WS has no `.mochi/imports` (C15b,
`Impl/Agent/HeaderGraph.lean`), in `.mochi/imports`'s format. Used by
`tools/header_graph_check.sh`. -/
open Mochi.Impl.Agent.HeaderGraph

partial def walk (root : System.FilePath) (rel : List String) : IO (List (List String × List UInt8)) := do
  let mut out := []
  for e in ← (rel.foldl (· / ·) root).readDir do
    if e.fileName ∈ [".lake", ".mochi", ".git"] then continue
    let r := rel ++ [e.fileName]
    if ← e.path.isDir then out := out ++ (← walk root r)
    else out := out ++ [(r, (← IO.FS.readBinFile e.path).toList)]
  return out

def main (args : List String) : IO UInt32 := do
  let [ws] := args | IO.eprintln "usage: WS"; return 2
  let t0 ← IO.monoMsNow
  let fs ← walk ws []
  let g := headerGraph fs
  IO.print (String.fromUTF8! (render g).toByteArray)
  IO.eprintln s!"{g.length} modules, {(g.map (·.2.length)).sum} edges, {(← IO.monoMsNow) - t0} ms"
  return 0
