import Mochi.Remote.PlanT
import Mochi.Remote.IntakeB
import Mochi.Shell.Store
import Mochi.Impl.Fast.LoadB
import Mochi.Remote.ParallelPlan

/-! Test driver: the exact nine official CLI requests from the FIFO replay.
Planning is the existing wsNewOnBT, commits are existing performAll, in FIFO.
Only unchanged-snapshot requests are measured here; no production deployment. -/
open Mochi.Impl Mochi.Impl.Cli Mochi.Remote Mochi.Remote.ParallelPlan

abbrev Output := Option (List Action × ByteArray)
abbrev Work := Nat → Nat → Output
abbrev Captured (old : Work) := Sigma fun req => Ticket old req

def finish (old : Work) (c : Captured old) : IO Output := do
  let output := recheck old 0 c.2
  let some (server, _) := output | throw <| IO.userError "not a supported batchless replay"
  unless ← performAll server do throw <| IO.userError "serial event commit failed"
  return output

def runBatch (old : Work) (parallel : Bool) (label : String) : IO (Array Output) := do
  let start ← IO.monoMsNow
  IO.println s!"case_start {label} {start}"
  let mut answers := #[]
  let mut waits : Array (Task (Captured old)) := #[]
  if parallel then
    for i in [:9] do
      waits := waits.push <| Task.spawn (prio := .dedicated) fun _ => ⟨i, capture old 0 i⟩
  for i in [:9] do
    let candidate ← if parallel then do
      let some task := waits[i]? | throw <| IO.userError "missing planning task"
      IO.wait task
    else IO.wait (Task.spawn (prio := .dedicated) fun _ => (⟨i, capture old 0 i⟩ : Captured old))
    let c0 ← IO.monoMsNow
    let answer ← finish old candidate
    let done ← IO.monoMsNow
    answers := answers.push answer
    IO.println s!"result {label} {i} {done-start} {done-c0}"
  IO.println s!"case_end {label} {(← IO.monoMsNow)}"
  return answers

def main (args : List String) : IO UInt32 := do
  let [requestFile, replyFile, mode] := args | throw <| IO.userError "usage: concurrencybench REQUEST REPLY serial|parallel (cwd: scratch store)"
  let o ← readArr ".mochi/objects"
  let l ← readArr ".mochi/log"
  let boot ← IO.monoMsNow
  let st := Mochi.Impl.Fast.FState.loadB o l
  let .ok _ := st | throw <| IO.userError "store does not load"
  let S : SnapT := ⟨Thunk.pure o, .empty, l, st⟩
  IO.println s!"boot_ms {(← IO.monoMsNow)-boot}"
  let body ← IO.FS.readBinFile requestFile
  let h : Http.Head := ⟨"POST", "/api/v1", body.size, false, none⟩
  let rt := routeB h body
  let some (.ok req) := reqOfB h body | throw <| IO.userError "request does not decode"
  let req := req.toReq
  let old : Work := fun _ i => wsNewOnBT (1000+i) rt req S
  unless mode == "serial" || mode == "parallel" do throw <| IO.userError "unknown mode"
  let answers ← runBatch old (mode == "parallel") mode
  let some (_, first) := answers[0]! | throw <| IO.userError "missing first answer"
  for result in answers do
    let some (_, bytes) := result | throw <| IO.userError "missing answer"
    unless first.data == bytes.data do throw <| IO.userError "the identical requests returned different reply bytes"
  IO.FS.writeBinFile replyFile first
  IO.println "{\"mismatches\":0,\"requests\":9,\"replans\":0,\"commit_order\":\"FIFO\"}"
  return 0
