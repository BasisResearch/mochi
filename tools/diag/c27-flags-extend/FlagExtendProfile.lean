import FlagExtendBaseline
import Mochi.Hot.BootTreeCache

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def emit (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let hold ← IO.mkRef (f ())
  let dt := (← IO.monoMsNow) - t
  return (← hold.get, dt)

def counters (label : String) : IO Unit := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  emit s!"process label={label} mono_ms={← IO.monoMsNow} stat={stat.trimAscii.toString}"
  for ent in ← (System.FilePath.mk "/proc/self/task").readDir do
    try
      let sched ← IO.FS.readFile (ent.path / "schedstat")
      emit s!"task label={label} tid={ent.fileName} schedstat={sched.trimAscii.toString}"
    catch _ => pure ()

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: flags_extend_profile PRIVATE_STORE")
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let (loaded, ms) ← timed fun _ => loadRowsTreeB ob lb
  let .ok (st, rows) := loaded | throw (IO.userError "private fixture must load")
  let some cid := st.main.back? | throw (IO.userError "fixture must have a landing")
  let some c := ResolveThin.change st cid | throw (IO.userError "missing last change")
  let kept := rows.filter (fun r => r.1 != cid)
  emit s!"loaded_ms={ms} landings={st.main.size} flagged={rows.length} last={cid} deps={c.deps} reads={c.reads.length} kept={kept.length}"
  match c.deps with
  | [d] =>
    let k := (mainPos st).getD d 0
    emit s!"base={d} base_index={k} linear={(linBits st)[k]?}"
  | _ => emit "multiple_or_no_dependencies=true"
  counters "old_begin"
  emit s!"extend_begin_mono_ms={← IO.monoMsNow}"
  let (actual, dt) ← timed fun _ => FlagExtendBaseline.extend st (st.main.size-1) kept
  counters "old_end"
  let same := decide (actual = rows)
  emit s!"extend_end_mono_ms={← IO.monoMsNow} extend_ms={dt} rows={actual.length} equal={same}"
  unless same do throw (IO.userError "extension differs from complete reference rows")
  emit "mismatches 0"
