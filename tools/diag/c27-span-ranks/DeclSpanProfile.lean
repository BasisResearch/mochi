import SpanRanksBaseline
import Mochi.Remote.BootRowsOnce
import Mochi.Remote.ReplanViewsLoaded
import Mochi.Remote.ReqDecB
import Mochi.Hot.SpanRanks
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

@[noinline, nospecialize] def timedReader (label : String)
    (run : Unit → IO (List (Nat × String))) : IO (List (Nat × String)) := do
  IO.println s!"START {label}"
  (← IO.getStdout).flush
  let start ← IO.monoNanosNow
  let answer ← run ()
  IO.println s!"PHASE {label} {(← IO.monoNanosNow)-start} ns"
  return answer

@[noinline] def current (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :=
  DeclLinesCached.reads (st.changeView c.id) c
    (SpanRanks.withTable (ResolveOwn.groupedSpans st S c P))

def main (args : List String) : IO Unit := do
  let seed := args.getD 0 "."
  let objects ← IO.FS.readBinFile (seed++"/.mochi/objects")
  let log ← IO.FS.readBinFile (seed++"/.mochi/log")
  let st ← IO.ofExcept ((loadRowsTreeB objects log).map Prod.fst)
  let body ← IO.FS.readBinFile (args.getD 1 "request.bin")
  let some (.agent (.land ws ag it reads _) inp) := decodeReqB body | throw (IO.userError "land request decode")
  let some (.change base) := Base.parse inp.meta.base | throw (IO.userError "base decode")
  let tab := st.main.back?.map (TabI.build st)
  let files := (p4OnB st inp.files (some base)).1
  let stored := SnapshotMemo.landStoreG [] tab ⟨fun _ => objects.toList⟩ ⟨fun _ => log.toList⟩
    st files (wsDir ws) (ag.getD ws) it reads (some base) st.nextChange
  let some (.ok st2) := afterOn st stored.1 | throw (IO.userError "afterOn")
  let (st2, c, _) ← IO.ofExcept (Agent.ResolveThin.report st2 st.nextChange)
  let S := Mochi.Forge.Thin.storeOfT st2
  let P := inPastQ st2 c.id (pastQ st2 (ordOK st2) c.id)
  let run (old : Bool) := fun _ => do
    let r := if old then SpanRanksBaseline.declarations st2 S c P else current st2 S c P
    IO.println s!"reads={r.length} checksum={r.foldl (fun n e => n+e.1+e.2.utf8ByteSize) 0}"
    return r
  let a ← timedReader "old" (run true)
  let b ← timedReader "new" (run false)
  let c ← timedReader "new-repeat" (run false)
  let d ← timedReader "old-repeat" (run true)
  let mismatches := if a == b && a == c && a == d then 0 else 1
  IO.println s!"mismatches {mismatches}"
  unless mismatches == 0 do throw (IO.userError "declaration reads differ")
