import Mochi.Foot.ReportFlagsThin
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def sameReport (a b : Except String Report) : Bool :=
  match a,b with
  | .error x,.error y => x == y
  | .ok x,.ok y => x.flags == y.flags && x.staleBy == y.staleBy && x.conflicts == y.conflicts
  | _,_ => false

def main : IO UInt32 := do
  let .ok (st,_) := (default : FState).doSnapshotBA
      (mkWorkspaceB [(["a.txt"],"a\nb\n".toUTF8),(["b.txt"],"b\n".toUTF8)]) none "seed" "seed" []
    | throw (IO.userError "seed")
  let original := Rd.ofState st
  let some o := original.obj 1 | throw (IO.userError "seed object")
  let getters := [original.obj,fun _ => none,
    fun i => if i == 99 then some {o with id := 2} else original.obj i,
    fun i => if i == 99 then some {o with id := 99,reads := [[],["f","1"]],deps := [1,777]} else original.obj i]
  let mut count := 0
  let mut successes := 0
  let mut errors := 0
  for main in ([#[],#[1],#[1,1],#[99],#[1,99],#[777]] : List (Array Nat)) do
    for order in ([original.storeOrder,#[1,1,99],#[99,1,777]] : List (Array Nat)) do
      for get in getters do
        for writers in [original.writers,fun _ => [99,1,99]] do
          let R := {original with main,storeOrder := order,obj := get,writers}
          for cid in [0,1,99,777] do
            let old := (ReportRd.report R cid).map Prod.snd
            let new := ReportFlagsThin.report R cid
            unless sameReport old new do throw (IO.userError s!"report flags mismatch {count}")
            match new with
            | .ok _ => successes := successes+1
            | .error _ => errors := errors+1
            count := count+1
  unless successes > 0 && errors > 0 do throw (IO.userError "missing report/error coverage")
  IO.println s!"report flags comparisons {count}; reports {successes}; errors {errors}; mismatches 0"
  return 0
