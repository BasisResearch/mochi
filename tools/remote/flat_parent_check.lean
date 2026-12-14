import Mochi.Foot.FlatParent

/-! Compare every landing prefix of a tiny U regression fixture. Require a
nonlinear one-parent carry to occur, so the new branch cannot pass vacuously.
Run from spec/: lake env lean --run ../tools/remote/flat_parent_check.lean STORE
-/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def main (args : List String) : IO UInt32 := do
  let [store] := args | throw (IO.userError "expected tiny STORE")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let mut records : List Bytes := []
  let mut tab : Option TabI := none
  let mut checks := 0
  let mut carried := 0
  let mut changed := 0
  let mut misses := 0
  for payload in readLog lb.toList do
    records := records ++ [payload]
    let some record := (Record.codec Codec.bytes).decode payload |
      throw (IO.userError "undecodable record")
    if let .land _ := record then
      let .ok st := FState.loadB ob (frames records).toByteArray |
        throw (IO.userError "prefix does not load")
      let R := Rd.ofState st
      let cache := makeKeys R.obj R.storeOrder.toList
      let a := advanceFlatParent cache R tab
      let b := advanceFlatKeys cache R tab
      let data := fun (v : Option TabI) => v.map fun t => (t.c,t.m.toList)
      unless data a == data b do throw (IO.userError s!"table differs at {R.main.back?}")
      checks := checks+1
      match flatParent cache R,tab with
      | some fr,some t =>
        if fr.parent == t.c then
          for (f,_) in t.m.toList do
            if fr.writes.contains (fileKey f) then changed := changed+1
            else if R.headIs.isNone then carried := carried+1
        else misses := misses+1
      | _,_ => misses := misses+1
      tab := a
  unless carried > 0 && changed > 0 && misses > 0 do
    throw (IO.userError s!"coverage missing: nonlinear={carried}, changed={changed}, misses={misses}")
  IO.println s!"prefixes {checks}; nonlinear entries carried {carried}; changed entries {changed}; misses {misses}; mismatches 0"
  return 0
