import Mochi.Impl.Fast.CkptB
import Mochi.Crash.Cli
import Mochi.Crash.Ckpt
import Mochi.Search.Cli
import Mochi.Forge.Api
import Mochi.Shell.ReadHook
import Mochi.Impl.Agent.Cli
import Mochi.Forge.Fast
import Mochi.Shell.Store
import Mochi.Remote.Server
import Mochi.Forge.Site
import Std.Time

/-!
# The `mochi` executable: the I/O shell

The only unverified code. These functions read and write bytes; the few
decisions they make (when to print, when to exit, refusing a missing store)
are listed in `docs/TCB.md`. Every command is one process of the proved store protocol
`Mochi.Crash.wal` (`runProc` follows `walNext`; `Mochi.Crash.cli_t10`), and
`Mochi.Impl.Fast.runCB` decides what the command does with the store it
loaded and the checkpoint `.mochi/head`: it is `runC` with the checkpoint as a
`ByteArray` (`runCB_eq`), `runC` emits exactly the actions of `Fast.run`
(`runC_refines`), and `Fast.run` prints exactly what the reference
`Mochi.Impl.Cli.run` prints (`Fast.twin_outputs`). A checkpoint is written
after the command's batch is acknowledged, by `Mochi.Crash.ckNext`
(`ckpt_atomic`). Each function is listed in `docs/TCB.md`.
-/

open Mochi.Impl Mochi.Impl.Cli

/-- `mochi forge QUERY`: one read-only process of the store protocol. Its
`make` runs `Forge.Fast.serveC` as `shellServe` does: through the checkpoint
`.mochi/head` without the objects first, with them if asked
(`Forge.Fast.serveC_eq`: it prints exactly `Forge.Api.serve`, which never has a
batch, `Forge.Api.forge_readonly`). -/
def forge (qs : List String) : IO UInt32 := do
  -- `mochi forge site` (C16): everything the viewer shows, through the checkpoint path
  if qs == ["site"] then
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    let ck := (← readArr (inStore Mochi.Crash.headF)).toList
    let make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray := fun co cl =>
      let acts := match Mochi.Forge.Site.serveSiteC ck cl none with
        | [.needObjects] => Mochi.Forge.Site.serveSiteC ck cl (some co)
        | acts => acts
      (none, acts.filterMap fun a => match a with | .act x => some x | _ => none, [])
    return ← runProc make .bootO (none, [], []) false
  let some q := Mochi.Forge.Api.parseQuery qs | do
    (← IO.getStderr).putStr Mochi.Forge.Api.usage; return 2
  unless ← (mochiDir : System.FilePath).pathExists do
    (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
  let ck := (← readArr (inStore Mochi.Crash.headF)).toList
  let make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray := fun co cl =>
    let acts := match Mochi.Forge.Fast.serveC q ck cl none with
      | [.needObjects] => Mochi.Forge.Fast.serveC q ck cl (some co)
      | acts => acts
    let plain := acts.filterMap fun a => match a with | .act x => some x | _ => none
    let (b, m) := Mochi.Crash.batchOf plain
    (b, m, [])
  runProc make .bootO (none, [], []) false

/-- What the shell reads for an agent command: the walk of its directory
(`ACmd.dir?`) if it exists, its `.mochi/base` and `.mochi/reads` (empty if
absent), and the clock. -/
def agentInput (cmd : Mochi.Impl.Agent.ACmd) : IO Mochi.Impl.Agent.Input := do
  let mut inp : Mochi.Impl.Agent.Input := {}
  if let some d := cmd.dir? then
    if ← (d : System.FilePath).isDir then
      -- land/resolve with the Linux capture running (`MOCHI_READS_LOG`): the read set is the
      -- files opened in the workspace since its start mark (docs/linux.md), taken before the walk
      -- below opens them all, and the barrier, which the landing records as the next start mark;
      -- otherwise `.mochi/reads`. Rendered one workspace-relative path per line (`parseReads`).
      let captured ← match cmd with
        | .land .. | .resolve .. => ReadHook.capturedReads d
        | _ => pure none
      let reads ← match captured with
        | some (rs, _) => pure (String.join (rs.map fun r => "/".intercalate r ++ "\n")).toUTF8.toList
        | none => readOrEmpty (Mochi.Impl.Agent.readsFile d)
      -- C17's gate inputs: the policy, the facts of `main` and the workspace's facts, all
      -- written by `leanfacts`. Absent means the gate reports that it did not run.
      let pinned ← readOrEmpty Mochi.Impl.Agent.pinnedFile
      let facts ← readOrEmpty Mochi.Impl.Agent.factsFile
      let wsFacts ← readOrEmpty (Mochi.Impl.Agent.wsFactsFile d)
      let base ← readOrEmpty (Mochi.Impl.Agent.baseFile d)
      let mark := match captured with | some (_, m) => m | none => ""
      inp := { inp with files := ← walk d [], base, reads, pinned, facts, wsFacts, mark }
  let now ← Std.Time.Timestamp.now
  return { inp with now := now.toMillisecondsSinceUnixEpoch.toInt.toNat }

/-- The agent commands (C13): one process of the store protocol with `make` =
`batchOf` of `Agent.runA` and no checkpoint. The shell walks the command's
directory (`ACmd.dir?`) if it exists, reads its `.mochi/base` and `.mochi/reads`
(empty if absent) and the clock; the core decides everything else. -/
def agent (cmd : Mochi.Impl.Agent.ACmd) : IO UInt32 := do
  let inp' ← agentInput cmd
  runProc (fun co cl => let (b, m) := Mochi.Crash.batchOf (Mochi.Impl.Agent.runA cmd inp' co cl); (b, m, []))
    .bootO (none, [], []) false

/-! ## Remote commands (C18)

`--remote URL` agent commands, `clone` and `pull` talk to `mochid` over
HTTPS with `curl`. Nothing curl returns is trusted: the core decodes the reply
(`Remote.decodeResp`) and checks it (`Remote.clientActs`, `Remote.pullApply`). -/

/-- The remote's bearer token: `MOCHI_TOKEN`, else `~/.config/mochi/token`. -/
def remoteToken : IO (Option String) := do
  if let some t ← IO.getEnv "MOCHI_TOKEN" then return some t
  let some home ← IO.getEnv "HOME" | return none
  let f : System.FilePath := home ++ "/.config/mochi/token"
  if ← f.pathExists then return some (← IO.FS.readFile f) else return none

/-- POST `body` to `url` with `curl`; the response body, or an error. The
token (`remoteToken`) is sent as a bearer token (through a private header
file, not the command line). -/
def httpPost (url : String) (body : ByteArray) : IO (Except String ByteArray) := do
  let tok ← remoteToken
  let hdr ← match tok with
    | some t =>
      let (h, p) ← IO.FS.createTempFile
      h.putStr s!"Authorization: Bearer {t.trimAscii}\n"; h.flush
      pure (some p)
    | none => pure none
  let args := #["-sS", "--fail-with-body", "-X", "POST", "-H", "Content-Type: application/octet-stream",
    "--data-binary", "@-"] ++ (match hdr with | some p => #["-H", s!"@{p}"] | none => #[]) ++ #[url]
  try
    let child ← IO.Process.spawn { cmd := "curl", args, stdin := .piped, stdout := .piped, stderr := .piped }
    child.stdin.write body; child.stdin.flush
    let (_, child) ← child.takeStdin
    let errTask ← IO.asTask child.stderr.readToEnd
    let out ← child.stdout.readBinToEnd
    let err ← IO.ofExcept errTask.get
    let code ← child.wait
    if code = 0 then return .ok out
    let text := (String.fromUTF8? out).getD ""
    return .error s!"error: the remote refused or could not be reached ({err.trimAscii}) {text.trimAscii}\n"
  finally
    if let some p := hdr then try IO.FS.removeFile p catch _ => pure ()

/-- `mochi CMD --remote URL`: the agent command on the remote's store. -/
def remoteAgent (url : String) (cmd : Mochi.Impl.Agent.ACmd) : IO UInt32 := do
  let inp ← agentInput cmd
  let req := Mochi.Remote.encodeReq (.agent cmd inp)
  match ← httpPost (Mochi.Remote.endpoint url) req.toByteArray with
  | .error e => (← IO.getStderr).putStr e; return 1
  | .ok b =>
    let acts := Mochi.Remote.clientActs cmd (Mochi.Remote.decodeResp b.toList)
    let ok ← performAll acts
    return codeOf acts ok

/-- The store protocol's boot, up to its report: the store's bytes. -/
partial def bootRead (c : Mochi.Crash.Ctl) : IO (Option (Bytes × Bytes)) :=
  match Mochi.Crash.walNext c with
  | .call x k => do bootRead (k (← sys x))
  | .emit (.recovered ..) _ => return Mochi.Crash.loadedOf c
  | .emit _ k => bootRead k
  | _ => return none

/-- `mochi pull`: the remote's changes after the local store's, appended as
one batch of the store protocol. -/
def pull (url : String) : IO UInt32 := do
  let some (co, cl) ← bootRead .bootO | do
    (← IO.getStderr).putStr "error: a system call failed; the next mochi command will recover the store\n"; return 1
  match ← httpPost (Mochi.Remote.readEndpoint url) (Mochi.Remote.encodeReq (Mochi.Remote.pullReq co cl)).toByteArray with
  | .error e => (← IO.getStderr).putStr e; return 1
  | .ok b =>
    let some r := Mochi.Remote.decodeResp b.toList | do
      (← IO.getStderr).putStr "error: malformed reply from the remote\n"; return 1
    runProc (fun co' cl' => let (b, m) := Mochi.Remote.pullMake co cl r co' cl'; (b, m, [])) .bootO (none, [], []) false

/-- `mochi clone URL [DIR]`: a new store in `DIR` holding the remote's. -/
def clone (url dir : String) : IO UInt32 := do
  if ← ((dir : System.FilePath) / mochiDir).pathExists then
    (← IO.getStderr).putStr s!"error: {dir} already has a store\n"; return 1
  IO.FS.createDirAll dir
  IO.Process.setCurrentDir dir
  let code ← pull url
  if code = 0 then IO.FS.writeFile Mochi.Remote.remoteFile (url ++ "\n")
  return code

/-- The remote a store was cloned from. -/
def savedRemote : IO (Option String) := do
  let f : System.FilePath := Mochi.Remote.remoteFile
  if ← f.pathExists then return some (← IO.FS.readFile f).trimAscii.toString else return none

def run (args : List String) : IO UInt32 := do
  -- remote commands (C18)
  match args with
  | ["clone", url] => return ← clone url "."
  | ["clone", url, dir] => return ← clone url dir
  | "pull" :: rest =>
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (use mochi clone URL)\n"; return 1
    let url ← match rest with
      | [u] => pure (some u)
      | _ => savedRemote
    let some url := url | do (← IO.getStderr).putStr "usage: mochi pull [URL]\n"; return 2
    return ← pull url
  | _ => pure ()
  if let (some url, "search" :: q) := Mochi.Remote.takeRemote args then
    match ← httpPost (Mochi.Remote.readEndpoint url) (Mochi.Remote.encodeReq (.search q)).toByteArray with
    | .error e => (← IO.getStderr).putStr e; return 1
    | .ok b =>
      let acts := Mochi.Remote.readActs (Mochi.Remote.decodeResp b.toList)
      return codeOf acts (← performAll acts)
  if let (some url, rest) := Mochi.Remote.takeRemote args then
    let some cmd := Mochi.Impl.Agent.parseA rest | do
      (← IO.getStderr).putStr Mochi.Impl.Agent.usageA; return 2
    return ← remoteAgent url cmd
  -- agent workflow commands (C13)
  if let some cmd := Mochi.Impl.Agent.parseA args then
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    return ← agent cmd
  -- `mochi search`: read-only, one process of the protocol with no batch
  if let "search" :: rest := args then
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    return ← runProc (fun co cl => (none, Mochi.Search.run rest co cl, [])) .bootO (none, [], []) false
  if let "forge" :: qs := args then return ← forge qs
  let some cmd := parse args | do
    (← IO.getStderr).putStr usage; (← IO.getStderr).putStr Mochi.Impl.Agent.usageA; return 2
  match cmd with
  | .init => pure ()
  | .recover => pure ()
  | _ =>
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
  let files ← match cmd with
    | .snapshot dir .. => walk dir []
    | _ => pure []
  let ck ← readArr (inStore Mochi.Crash.headF)
  let make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray := fun co cl =>
    match cmd with
    | .init => (none, [say "initialised .mochi\n"], [])
    | .recover => (none, [say "recovered\n"], [])
    | cmd =>
      -- as `shellRun`: without the objects first, with them only if asked
      let acts := match Mochi.Impl.Fast.runCB cmd ck cl none files with
        | [.needObjects] => Mochi.Impl.Fast.runCB cmd ck cl (some co) files
        | acts => acts
      let plain := acts.filterMap fun a => match a with | .act x => some x | _ => none
      let hs := acts.filterMap fun a => match a with | .writeHead b => some b | _ => none
      let (b, msgs) := Mochi.Crash.batchOf plain
      (b, msgs, hs)
  runProc make .bootO (none, [], []) false

def main (args : List String) : IO UInt32 := do
  ReadHook.registerPid   -- Linux read-set capture: mochi's own reads are not the agent's (docs/linux.md)
  let lock ← lockStore
  let code ← run args
  -- the handle is used here, so it stays open (and locked) until now
  if let some h := lock then h.unlock
  return code
