import DeclMarksBaseline
import Mochi.Hot.DeclMarks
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

@[noinline, nospecialize] def timedStatements (label : String)
    (run : Unit → IO (List (List Nat))) : IO (List (List Nat)) := do
  IO.println s!"START {label}"
  (← IO.getStdout).flush
  let start ← IO.monoNanosNow
  let answer ← run ()
  IO.println s!"PHASE {label} {(← IO.monoNanosNow)-start} ns"
  return answer

@[noinline, nospecialize] def timedNat (label : String) (run : Unit → IO Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  let n ← run ()
  IO.println s!"PHASE {label} {(← IO.monoNanosNow)-start} ns; count={n}"
  return n

@[noinline, nospecialize] def timedRows (run : Unit → IO (List DeclMarks.Row)) : IO (List DeclMarks.Row) := do
  let start ← IO.monoNanosNow
  let rs ← run ()
  IO.println s!"PHASE parser-and-markers {(← IO.monoNanosNow)-start} ns"
  return rs

@[noinline] def statements (v : FView) (ds : List Search.Decl) : List (List Nat) :=
  let cache := DeclMarks.table (DeclMarks.rows v.fileLines (livePairs v))
  ds.map fun e => DeclMarks.stmt ((DeclMarks.lookup cache e.path).getD {}) e

@[noinline] def current (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :=
  DeclMarks.reads (st.changeView c.id) c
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
  let v := st2.changeView c.id
  let _ ← timedNat "parser-only" fun _ => do
    let ds := declsV v
    IO.println s!"declarations={ds.length}"
    return ds.length
  let rs ← timedRows fun _ => do
    let rs := DeclMarks.rows v.fileLines (livePairs v)
    IO.println s!"declarations={(rs.flatMap (·.1)).length} rows={rs.length}"
    return rs
  let ds := rs.flatMap (·.1)
  let da := ds.toArray
  let ts := Std.HashSet.ofList (touched c)
  let written := (List.range ds.length).filter fun i => ((da[i]?).map fun d => d.ids.any ts.contains).getD false
  let w := Std.HashSet.ofList written
  let used := (dedupH (written.flatMap (Search.Index.usesIn da (Search.groupByLast da)))).filter fun j => !w.contains j
  let thms := used.filterMap fun j => (da[j]?).filter fun d => isThmKind d.kind
  IO.println s!"used-theorems={thms.length} paths={((thms.map (·.path)).eraseDups).length}"
  let statementRun (old : Bool) := fun _ => do
    let r := if old then DeclMarksBaseline.statements v thms else
      let cache := DeclMarks.table rs
      thms.map fun d => DeclMarks.stmt ((DeclMarks.lookup cache d.path).getD {}) d
    IO.println s!"ids={r.foldl (fun n xs => n+xs.length) 0}"
    return r
  let sa ← timedStatements "statement-old" (statementRun true)
  let sb ← timedStatements "statement-new" (statementRun false)
  let sc ← timedStatements "statement-new-repeat" (statementRun false)
  let sd ← timedStatements "statement-old-repeat" (statementRun true)
  unless sa == sb && sa == sc && sa == sd do throw (IO.userError "statement ids differ")
  let run (old : Bool) := fun _ => do
    let r := if old then DeclMarksBaseline.reads (st2.changeView c.id) c (SpanRanks.withTable (ResolveOwn.groupedSpans st2 S c P)) else current st2 S c P
    IO.println s!"reads={r.length} checksum={r.foldl (fun n e => n+e.1+e.2.utf8ByteSize) 0}"
    return r
  let a ← timedReader "old" (run true)
  let b ← timedReader "new" (run false)
  let c ← timedReader "new-repeat" (run false)
  let d ← timedReader "old-repeat" (run true)
  let mismatches := if a == b && a == c && a == d then 0 else 1
  IO.println s!"mismatches {mismatches}"
  unless mismatches == 0 do throw (IO.userError "declaration reads differ")
