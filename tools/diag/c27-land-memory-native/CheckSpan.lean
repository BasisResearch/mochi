import Mochi.Foot.LandSpanShared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot Mochi.Forge

def main : IO UInt32 := do
  let .ok (st,_) := (default : FState).doSnapshotBA
      (mkWorkspaceB [(["a.txt"],"a\nb\n".toUTF8),(["b.txt"],"b\n".toUTF8)]) none "seed" "seed" []
    | throw (IO.userError "seed")
  let some o := st.changes[1]? | throw (IO.userError "seed object")
  let original := Rd.ofState st
  let R := {original with obj := fun i => if i == 99 then some {o with id := 2} else original.obj i}
  let mut count := 0
  for tag in [1,99,777] do
    let cache := LandSpan.cacheGroup R.obj tag
    for cid in [0,1,2] do
      for P in ([fun _ => false,fun _ => true,fun i => i % 2 == 0] : List (Nat → Bool)) do
        for key in ([[],["f","1"],["f","6"],["unknown"]] : List Path) do
          for ids in ([[],[1],[99,1,99,777],[2,1]] : List (List Nat)) do
            let new := LandSpan.ops R tag cache cid P key ids
            let old := (((ids.filterMap fun i => (R.obj i).map Thin.expandT).filter
              fun d => d.id == cid || P d.id).flatMap fun d => lopsIn (groupEdits d.edits) key)
            unless new == old do throw (IO.userError s!"span operations mismatch {count}")
            count := count+1
  IO.println s!"span comparisons {count}; mismatches 0"
  return 0
