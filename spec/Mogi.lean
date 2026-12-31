import Mochi.Shell.Retry
import Mochi.Git.Mogi
import Mochi.Git.HistoryL
import Mochi.Git.Export
import Mochi.Impl.Agent.ModeDiff
import Std.Time

/-!
# `mogi`: the I/O shell

The only unverified code in `mogi`, listed in `docs/TCB.md`. It runs git,
reads its output as bytes, hands them to the proved core
(`Mochi.Git.Mogi.runImport`) and prints the result. It has no logic of its
own: no parsing, no hashing, no decisions. Nothing it returns is trusted:
the core hashes every object it is given.
-/

open Mochi.Git Mochi.Git.Mogi

/-- Run `git -C dir args`; its stdout as text. -/
def gitText (dir : String) (args : List String) : IO String := do
  let out ← IO.Process.output { cmd := "git", args := (["-C", dir] ++ args).toArray }
  if out.exitCode ≠ 0 then throw (IO.userError out.stderr)
  pure out.stdout

/-- `git rev-list --objects --no-object-names --no-walk COMMITS | git cat-file --batch`:
the objects of exactly these commits' trees, as raw bytes. -/
def gitBatchCommits (dir : String) (commits : List String) : IO ByteArray := do
  let script := "d=\"$1\"; shift; git -C \"$d\" rev-list --objects --no-object-names --no-walk \"$@\" | git -C \"$d\" cat-file --batch"
  let child ← IO.Process.spawn
    { cmd := "sh", args := (["-c", script, "sh", dir] ++ commits).toArray, stdout := .piped }
  let out ← child.stdout.readBinToEnd
  let _ ← child.wait
  pure out

/-- `git rev-list --objects args | git cat-file --batch`, as raw bytes. -/
def gitBatch (dir : String) (args : List String) : IO ByteArray := do
  let script := "d=\"$1\"; shift; git -C \"$d\" rev-list --objects --no-object-names \"$@\" | git -C \"$d\" cat-file --batch"
  let child ← IO.Process.spawn
    { cmd := "sh", args := (["-c", script, "sh", dir] ++ args).toArray, stdout := .piped }
  let out ← child.stdout.readBinToEnd
  let _ ← child.wait
  pure out

/-- Read a file's bytes; an absent file reads as empty. -/
def readBytes (p : System.FilePath) : IO (List UInt8) := do
  if ← p.pathExists then return (← IO.FS.readBinFile p).toList else return []

/-- Perform one `mochi` action; `false` if it reports an error. -/
def perform : Mochi.Impl.Cli.Action → IO Bool
  | .out b => do (← IO.getStdout).write b.toByteArray; return true
  | .err m => do (← IO.getStderr).putStr m; return false
  | .mkdir d => do IO.FS.createDirAll d; return true
  | .append f b => do
    let h ← IO.FS.Handle.mk f .append
    h.write b.toByteArray
    h.flush
    return true
  | .write f b => do IO.FS.writeBinFile f b.toByteArray; return true
  | .appendAfter f b => do
    let h ← IO.FS.Handle.mk f .append
    h.write b.toByteArray
    h.flush
    return true
  | .rmtree d => do
    if ← (d : System.FilePath).isDir then IO.FS.removeDirAll d
    return true
  | .exit _ => return true

/-- Hold an exclusive lock on `.mochi/lock` while reading the store (as `mochi` does). -/
def lockStore : IO (Option Mochi.Shell.StoreLock) := do
  if ← Mochi.Shell.Fs.isDir Mochi.Impl.Cli.mochiDir then
    Mochi.Shell.lockFile ((Mochi.Impl.Cli.mochiDir : System.FilePath) / "lock") true
  else return none

/-- `git -C dir fast-import --quiet --force` with `stream` on stdin; `true` if it exits 0. -/
def gitFastImport (dir : String) (stream : ByteArray) : IO Bool := do
  let child ← IO.Process.spawn
    { cmd := "git", args := #["-C", dir, "fast-import", "--quiet", "--force"],
      stdin := .piped, stdout := .null, stderr := .inherit }
  let (stdin, child) ← child.takeStdin
  stdin.write stream
  stdin.flush
  let code ← child.wait
  return code == 0

/-- `mogi export` (C13 part 5): the core picks the files (`exportFiles`) and the
stream (`fastImport`); git writes them; the core checks what git has under the
branch by reading it back (`exportCheck`). -/
def exportMain (dir branch : String) (json : Bool) : IO UInt32 := do
  let lock ← lockStore
  let objs ← readBytes Mochi.Impl.Cli.objFile
  let log ← readBytes Mochi.Impl.Cli.logFile
  if let some h := lock then h.unlock
  let fail (m : String) : IO UInt32 := do
    IO.print (Mochi.Git.Export.exportReport json false branch "" m 0); pure 1
  match Mochi.Git.Export.exportFiles objs log with
  | .error e => fail e
  | .ok W =>
    let format ← try gitText dir ["rev-parse", "--show-object-format"] catch e => return ← fail (toString e)
    let some H := Mochi.Git.HashFn.ofFormat format.trimAscii.toString | fail s!"unknown object format {format}"
    let now ← Std.Time.Timestamp.now
    let secs := (now.toMillisecondsSinceUnixEpoch.toInt / 1000).toNat
    let stream := Mochi.Git.Export.fastImport W (Mochi.Git.Export.exportModes (Mochi.Git.Export.modeTable objs log)) branch secs
      "mochi: main exported by mogi"
    unless ← gitFastImport dir stream.toByteArray do return ← fail "git fast-import failed"
    let hex ← try gitText dir ["rev-parse", s!"refs/heads/{branch}"] catch e => return ← fail (toString e)
    let batch ← gitBatchCommits dir [hex.trimAscii.toString]
    match Mochi.Git.Export.exportCheck H batch hex W with
    | .error e => fail e
    | .ok () => IO.print (Mochi.Git.Export.exportReport json true branch hex "" W.length); pure 0

def main (args : List String) : IO UInt32 := do
  if let "export" :: rest := args then
    match Mochi.Git.Export.parseExport rest with
    | some (dir, branch, json) => return ← exportMain dir branch json
    | none => IO.eprint Mochi.Git.Export.exportUsage; return 2
  match parseArgs args with
  | .error e => IO.eprint e; pure 2
  | .ok .help => IO.print usage; pure 0
  | .ok (.import o) =>
    let format ← gitText o.dir ["rev-parse", "--show-object-format"]
    let head ← gitText o.dir ["rev-parse", o.rev ++ "^{commit}"]
    if o.mochi then
      let revs ← gitText o.dir ["rev-list", "--first-parent", "--reverse", head.trimAscii.toString]
      match startMochi format [] [], planWindows o revs with
      | .error e, _ => IO.eprintln e; pure 1
      | _, .error e => IO.eprintln e; pure 1
      | .ok s₀, .ok ws =>
        -- Imports are offline inputs. Never open an existing store for append.
        IO.FS.createDir Mochi.Impl.Cli.mochiDir
        let some lock ← lockStore | throw (IO.userError "cannot lock fresh import")
        if (← (Mochi.Impl.Cli.objFile : System.FilePath).pathExists) ||
           (← (Mochi.Impl.Cli.logFile : System.FilePath).pathExists) then
          throw (IO.userError "nonempty import destination")
        let mut s := s₀
        for w in ws do
          let batch ← gitBatchCommits o.dir (windowArgs w)
          match importWindowL gitLabelH s w batch with
          | .error e => IO.eprintln e; return 1
          | .ok (s', acts) =>
            for a in acts do
              let _ ← perform a
            s := s'
        -- C27-R-modes: the executable bits and symlinks of the imported head. The content is
        -- what the verified import landed; the MODES are read from git's own listing, as the
        -- mirror's keepmodes reads them, and landed as one change whose only edits are mode
        -- changes (`FState.doChmods`). Without this every imported file is a plain file and
        -- keepmodes is the only thing that can ever put a bit back.
        let lsTree ← try gitText o.dir ["ls-tree", "-r", "--full-tree", head.trimAscii.toString]
          catch _ => pure ""
        let wanted : List (List String × Mochi.Tree.Kind) :=
          (lsTree.splitOn "\n").filterMap fun line =>
            match line.splitOn "\t" with
            | [info, path] =>
              let m := ((info.splitOn " ").headD "")
              if m == "100755" then some (Mochi.Impl.Cli.splitPath path, Mochi.Tree.Kind.exe)
              else if m == "120000" then some (Mochi.Impl.Cli.splitPath path, Mochi.Tree.Kind.link)
              else none
            | _ => none
        do
          let tops := (s.st.headView.get Mochi.Impl.treePath).treeOps.toList
          let t := Mochi.Impl.Agent.lenientTree tops
          -- only where the store disagrees with git, so a re-import lands nothing when the
          -- modes already match and lands a DROP when git no longer has the bit
          let ms := Mochi.Impl.Agent.modeDiff tops t wanted
          unless ms.isEmpty do
            match s.st.doChmods ms "mogi" s!"git: file modes of {head.trimAscii}" with
            | .error e => IO.eprintln s!"mogi: could not land the file modes: {e}"
            | .ok (st', acts) =>
              for a in acts do
                let _ ← perform a
              s := { s with st := st' }
        lock.unlock
        IO.print (finishMessage s)
        pure 0
    else
      let batch ← gitBatch o.dir (revListArgs o head.trimAscii.toString)
      let (report, ok) := runImport o format head batch
      IO.print report
      pure (if ok then 0 else 1)
