import SpanRanksBaseline
import Mochi.Hot.SpanRanks
open Mochi Mochi.Lines Mochi.Impl Mochi.Impl.Agent
open SpanRanks

def anchor (n : Nat) : Anchor :=
  match n % 7 with | 0 => .start | 1 => .stop | _ => .atom (n % 13)

@[noinline, nospecialize] def timedCheck (label : String) (run : Unit → IO Bool) : IO Bool := do
  IO.println s!"START {label}"
  (← IO.getStdout).flush
  let start ← IO.monoNanosNow
  let answer ← run ()
  IO.println s!"SCALING {label} ns={(← IO.monoNanosNow)-start}"
  return answer

def main : IO Unit := do
  let mut cases := 0
  for seed in [:2400] do
    let st := (List.range (seed%27)).map fun i => (i*5+seed)%17
    let ids := (List.range (seed%13)).map fun i => (i*3+seed)%23
    let ops : List Lines.Op := (List.range (seed%19)).map fun i =>
      ⟨(i+seed)%17, if (i+seed)%4 == 0 then .del ((i*3+seed)%19)
        else .ins (anchor (seed+i)) (anchor (seed+i*3+7)), [seed%5, i%3]⟩
    unless fwd ops st == SpanRanksBaseline.fwd ops st do
      throw (IO.userError s!"edge mismatch seed={seed}")
    cases := cases+1
    unless prep ops == SpanRanksBaseline.prep ops do
      throw (IO.userError s!"preparation mismatch seed={seed}")
    cases := cases+1
    for pr in [(some st, []), (some st, [3,3,2]), (none, []), (none, [4,4,seed])] do
      unless use pr ids == SpanRanksBaseline.use pr ids do
        throw (IO.userError s!"span mismatch seed={seed}")
      cases := cases+1
    let tab := (List.range (seed%11)).map fun i =>
      ([toString ((seed+i)%4)], Thunk.pure (if i%3 == 0 then none else some st, [i,i]))
    for q in [:6] do
      let p := [toString q]
      unless withTable tab p ids == SpanRanksBaseline.withTable tab p ids do
        throw (IO.userError s!"path mismatch seed={seed}/{q}")
      cases := cases+1
  for seed in [:180] do
    let n := seed%41
    let inserts : List Lines.Op := (List.range n).map fun i =>
      ⟨i, .ins (if i == 0 then .start else .atom (i-1)) .stop, []⟩
    let deletes : List Lines.Op := ((List.range n).filter fun i => i%3 == 0).map fun i => ⟨n+i,.del i,[]⟩
    for ops in [inserts, inserts ++ deletes, inserts ++ inserts.take 1,
        inserts ++ [⟨n+1,.ins (.atom (n+999)) .stop,[]⟩]] do
      unless prep ops == SpanRanksBaseline.prep ops do
        throw (IO.userError s!"valid/deleted preparation mismatch {seed}")
      cases := cases+1
  IO.println s!"cases {cases}; mismatches 0"
  for n in [500,1000,2000,4000] do
    let st := List.range n
    let ops : List Lines.Op := st.map fun i =>
      ⟨i, .ins (if i == 0 then .start else .atom (i-1)) .stop, []⟩
    let before ← timedCheck s!"n={n} old" fun _ => do
      let v := SpanRanksBaseline.fwd ops st
      IO.println s!"result={v}"
      return v
    let after ← timedCheck s!"n={n} new" fun _ => do
      let v := fwd ops st
      IO.println s!"result={v}"
      return v
    unless before == after do throw (IO.userError "scaling mismatch")
    let ids := [n/4, n/2, n-1]
    let before ← timedCheck s!"n={n} old-span" fun _ => do
      let v := SpanRanksBaseline.use (some st, []) ids
      IO.println s!"span={v.length}"
      return v.contains (n/2)
    let after ← timedCheck s!"n={n} new-span" fun _ => do
      let v := inside st ids
      IO.println s!"span={v.length}"
      return v.contains (n/2)
    unless before == after do throw (IO.userError "span scaling mismatch")
