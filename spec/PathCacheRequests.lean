import Mochi.Impl.Agent.HeaderGraph
import Mochi.Remote.ReqB
import Mochi.Impl.Fast.LoadB

/-! Read-only test driver: identical version-3 requests for the before/after daemons.
The production fixture is never written. Only the output request directory is written.
resolve-replay freezes the cpfix2 inputs against its numbered production log prefix. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def makeRequests (args : List String) : IO UInt32 := do
  let dir := args[0]!
  let out := args[1]!
  let o ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let l ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let st ← match FState.loadB o l with
    | .error e => throw (IO.userError e)
    | .ok st => pure st
  let h ← match st.frontier with
    | [h] => pure h
    | _ => throw (IO.userError "fixture must have exactly one head")
  let files := viewFilesAny st st.headView
  let inp : InputB := {
    files := files.map fun (p, b) => (p, b.toByteArray)
    base := (Base.change h).render.toUTF8
    now := 1729 }
  let readCount := min files.length ((args[2]?.bind String.toNat?).getD files.length)
  let pending := ("\n".intercalate ((files.take readCount).map fun x => pathStr x.1) ++ "\n").toUTF8
  IO.FS.createDirAll out
  IO.FS.writeBinFile (out ++ "/refresh-empty-text.bin")
    (encodeAgentB (.refresh "ws/pathmap-probe" false) inp)
  IO.FS.writeBinFile (out ++ "/refresh-reads-json.bin")
    (encodeAgentB (.refresh "ws/pathmap-probe" true) {inp with reads := pending})
  IO.FS.writeBinFile (out ++ "/status-json.bin")
    (encodeAgentB (.status "ws/pathmap-probe" true) inp)
  IO.println s!"head={h} files={files.length} pending_reads={readCount} content_bytes={files.foldl (fun n x => n + x.2.length) 0}"
  return 0


partial def walkFilesB (root : System.FilePath) (rel : List String) : IO (List (List String × ByteArray)) := do
  let dir := rel.foldl (· / ·) root
  let mut out := #[]
  for e in ← dir.readDir do
    match (← e.path.metadata).type with
    | .dir => if !skipDir e.fileName then out := out ++ (← walkFilesB root (rel ++ [e.fileName])).toArray
    | .file => out := out.push (rel ++ [e.fileName], ← IO.FS.readBinFile e.path)
    | _ => pure ()
  return out.toList

def readOptional (p : System.FilePath) : IO ByteArray := do
  if ← p.pathExists then IO.FS.readBinFile p else pure .empty

/-- Freeze the actual cpfix2 resolve inputs against the production log prefix at its base.
Only OUT is written; the supplied store and workspace are read only. -/
def resolveReplay (store ws intentFile out : String) : IO UInt32 := do
  let b ← IO.FS.readBinFile s!"{ws}/.mochi/base"
  let some (.change n) := Base.parse b.toList | throw (IO.userError "expected a numbered workspace base")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let (some rs, true) := readRecords Codec.bytes lb.toList | throw (IO.userError "invalid fixture log")
  let keptLog := (rs.takeWhile fun rc => match rc with | .land c => c != n | _ => true) ++ [.land n]
  unless rs.contains (.land n) do throw (IO.userError s!"missing production base {n}")
  IO.FS.createDirAll s!"{out}/seed/.mochi"
  IO.FS.writeBinFile s!"{out}/seed/.mochi/objects" ob
  let log := (writeRecords Codec.bytes keptLog).toByteArray
  IO.FS.writeBinFile s!"{out}/seed/.mochi/log" log
  let .ok st := FState.loadB ob log | throw (IO.userError "prefix did not load")
  unless st.frontier == [n] do throw (IO.userError s!"unexpected frontier {st.frontier}")
  let files ← walkFilesB ws []
  let pending ← readOptional s!"{ws}/.mochi/reads"
  let facts ← readOptional s!"{ws}/.mochi/facts"
  let inp : InputB := {
    files := files
    base := b
    reads := pending
    wsFacts := facts
    imports := (HeaderGraph.render (HeaderGraph.headerGraphB files)).toByteArray
    now := 1729 }
  let intent := (← IO.FS.readFile intentFile).trimAscii.toString
  IO.FS.writeBinFile s!"{out}/resolve-replay.bin"
    (encodeAgentB (.resolve ["F465128", "F469063", "F623888"] "cpfix2" intent [] false) inp)
  IO.println s!"resolve-replay base={n} files={files.length} log_records={keptLog.length} object_bytes={ob.size}"
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["resolve-replay", store, ws, intentFile, out] := args then
    return ← resolveReplay store ws intentFile out
  if args.length < 2 then
    throw (IO.userError "usage: pathcacherequests STORE OUTPUT_DIR [READ_COUNT] | resolve-replay STORE WS INTENT OUT | verify[-refusal] RESPONSE...")
  if args.head? == some "verify-refusal" then
    for name in args.drop 1 do
      let bytes ← IO.FS.readBinFile name
      let some (.acts msgs) := decodeResp bytes.toList | throw (IO.userError "expected action response")
      unless exitOf msgs != some 0 && msgs.any (fun a => match a with
        | .err e => (e.splitOn "your base has conflicts").length > 1
        | _ => false) do throw (IO.userError "expected the actual undecided-base refusal")
      IO.println s!"PASS {name} actual undecided-base refusal, exit={exitOf msgs}"
    return 0
  if args.head? != some "verify" then return ← makeRequests args
  for name in args.drop 1 do
    let bytes ← IO.FS.readBinFile name
    match decodeResp bytes.toList with
    | some (.acts msgs) =>
      if exitOf msgs != some 0 then
        throw (IO.userError s!"{name}: command did not succeed")
      for msg in msgs do
        match msg with
        | .err e => throw (IO.userError s!"{name}: {e}")
        | _ => pure ()
      IO.println s!"PASS {name} actions={msgs.length} exit=0"
    | some (.fail e) => throw (IO.userError s!"{name}: refused: {e}")
    | _ => throw (IO.userError s!"{name}: invalid response")
  return 0
