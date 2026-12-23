import Mochi.Shell.Cas
import Mochi.Impl.Agent.Workspaces
import Std.Time

/-!
# Disk for parallel fleets: the floor, `workspace gc`, `workspace list`, `status`
(trusted shell; `docs/disk.md`, `docs/TCB.md`)

* **Floor.** `mochi workspace new` refuses, before touching anything, when the file
  system holding the workspaces has less free space than the floor
  (`MOCHI_DISK_FLOOR`, bytes with an optional `K`/`M`/`G` suffix; default 10G; `0`
  turns it off).
* **`mochi workspace gc`.** For each workspace under `ws/`: if `mochi workspace
  status` (proved: `statusActs`) says its files are exactly its base change's and
  nothing in it changed for `--grace` hours (default 1), it is removed: everything
  in it is on `main`. If it has edits not on `main` and nothing changed for `--idle`
  days (default 7), only its build outputs (`.lake`, derived data) are removed, and
  with `--discard-unlanded` the whole workspace. A workspace whose status cannot be
  read (no store, an older server) is never removed. `--dry-run` only reports.
* **`mochi workspace list`** reads the store's event log (`Workspaces.rows`): every
  workspace the store knows, its last use, and which are stale (`--idle DAYS`).
* **`mochi status`**: space used by the workspaces (sources and build outputs) and
  by the machine's object cache, the free space and the floor.
-/

namespace Mochi.Shell.Disk

open System Mochi.Impl.Agent

def gib : Nat := 1024 * 1024 * 1024

def showBytes (n : Nat) : String :=
  if n ≥ gib then s!"{n * 10 / gib / 10}.{n * 10 / gib % 10} GB"
  else if n ≥ 1024 * 1024 then s!"{n / (1024 * 1024)} MB"
  else s!"{n / 1024} KB"

/-- `MOCHI_DISK_FLOOR`: bytes, with an optional K/M/G suffix. -/
def parseSize (s : String) : Option Nat :=
  let s := s.trimAscii.toString
  let (num, mul) :=
    if s.endsWith "G" then ((s.dropEnd 1).toString, gib)
    else if s.endsWith "M" then ((s.dropEnd 1).toString, 1024 * 1024)
    else if s.endsWith "K" then ((s.dropEnd 1).toString, 1024)
    else (s, 1)
  num.toNat?.map (· * mul)

def floor : IO Nat := do
  match ← IO.getEnv "MOCHI_DISK_FLOOR" with
  | some s => return (parseSize s).getD (10 * gib)
  | none => return 10 * gib

def err (s : String) : IO Unit := do (← IO.getStderr).putStr s
def out (s : String) : IO Unit := do (← IO.getStdout).putStr s

/-- `none` if a new workspace may be made here, else why not. -/
def floorCheck : IO (Option String) := do
  let fl ← floor
  if fl == 0 then return none
  let free := (← Cas.freeBytes ".").toNat
  if free == 0 then return none   -- unknown: do not refuse
  if free < fl then
    return some s!"error: refusing to make a workspace: {showBytes free} free here, below the floor of {showBytes fl} (MOCHI_DISK_FLOOR). Free space first: `mochi workspace gc` removes landed workspaces and the build outputs of idle ones; `mochi status` shows what uses space.\n"
  return none

/-- Round up so sub-second writes cannot shorten the grace or idle period. -/
private def modifiedMs (md : IO.FS.Metadata) : Nat :=
  md.modified.sec.toNat * 1000 + (md.modified.nsec.toNat + 999999) / 1000000

def nowMs : IO Nat := do return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

private structure Scan where
  latest : Nat := 0
  entries : Array String := #[]
  lakes : Array String := #[]

/-- Include metadata and build outputs. Stop early only when both actions
are too early. Keep per-entry times so a different file cannot mask a write. -/
private partial def scanTree (d : FilePath) (cutoff : Nat) (scan : Scan)
    (stem : String := "") : IO Scan := do
  let mut s := scan
  for ent in ← d.readDir do
    let md ← ent.path.symlinkMetadata
    let t := md.modified
    let latest := max s.latest (modifiedMs md)
    if latest > cutoff then return { s with latest }
    -- A rescue left under a package must never be swept by a later GC.
    if ent.fileName.startsWith ".mochi-gc-" then throw (IO.userError "pending GC recovery")
    let rel := stem ++ ent.fileName
    let entry := s!"{rel.utf8ByteSize}:{rel}:{t.sec}:{t.nsec}:{md.byteSize}:{repr md.type}"
    s := { s with latest, entries := s.entries.push entry }
    if md.type == .dir then
      if ent.fileName == ".lake" then s := { s with lakes := s.lakes.push ent.path.toString }
      s ← scanTree ent.path cutoff s (rel ++ "/")
      if s.latest > cutoff then return s
  return s

/-- The two places a coreutils program may live, newest-first: Debian and Ubuntu put it
under `/usr/bin`, NixOS puts exactly one file there (`env`) and the rest in the system
profile. Pure, so the property that matters is checked and not merely asserted: BOTH
candidates are absolute. Resolving through `PATH` would let anything earlier on an
agent's `PATH` decide which trees `workspace gc` deletes. -/
private def candidates (name : String) : String × String :=
  ("/usr/bin/" ++ name, "/run/current-system/sw/bin/" ++ name)

#guard (candidates "stat").1.startsWith "/" && (candidates "stat").2.startsWith "/"
#guard (candidates "mktemp").1.startsWith "/" && (candidates "mktemp").2.startsWith "/"
#guard (candidates "stat").1 == "/usr/bin/stat"
#guard (candidates "stat").2 == "/run/current-system/sw/bin/stat"

/-- Where a coreutils program actually is on this machine. Where neither candidate
exists the caller's spawn throws exactly as it does today, and gc keeps the workspace
rather than guessing (1993/1994 did the same for curl in `Main.lean`). -/
private def systemTool (name : String) : IO String := do
  let (usr, sys) := candidates name
  if ← (System.FilePath.mk usr).pathExists then return usr
  return sys

/-- Lean's Metadata omits device and inode. Use lstat semantics and refuse
on unsupported systems, excessive argument lists or any missing path. -/
private def identity (d : FilePath) (lakes : Array String) (build := false) : IO String := do
  let paths := #[d.toString, (d / ".mochi").toString, (d / ".mochi/base").toString] ++ lakes
  let flags := if System.Platform.isOSX then #["-f", "%d:%i:%c"] else #["-c", "%d:%i:%Z"]
  let r ← IO.Process.output { cmd := ← systemTool "stat", args := flags ++ paths }
  if r.exitCode != 0 || (r.stdout.trimAscii.toString.splitOn "\n").length != paths.size then
    throw (IO.userError "cannot identify workspace")
  -- A rename changes the target's ctime and may change the workspace
  -- parent's ctime for a top-level .lake. Keep dev/inode and check mtime
  -- separately. Descendants, including .mochi/base, retain their ctimes.
  let mut ids := ""
  for line in r.stdout.trimAscii.toString.splitOn "\n", i in [:paths.size] do
    let [dev, ino, ct] := line.splitOn ":" | throw (IO.userError "invalid stat output")
    ids := ids ++ dev ++ ":" ++ ino ++ (if i == 0 || (build && i == 3) then "" else ":" ++ ct) ++ "\n"
  return ids

private def sample (d : FilePath) (cutoff : Nat) : IO (Option (Nat × String)) := do
  try
    let md ← d.symlinkMetadata
    if md.type != .dir then return none
    let t := modifiedMs md
    if t > cutoff then return some (t, "")
    if (← (d / ".mochi").symlinkMetadata).type != .dir ||
        (← (d / ".mochi/base").symlinkMetadata).type != .file then return none
    let root ← identity d #[]
    let s ← scanTree d cutoff { latest := t }
    if s.latest > cutoff then return some (s.latest, "")
    let ids ← identity d (s.lakes.qsort (· < ·))
    if !ids.startsWith root then return none
    let text := s!"{md.modified.sec}:{md.modified.nsec}\n{ids}" ++ String.join (s.entries.qsort (· < ·)).toList
    let rootId := Mochi.BuildCache.sha256Hex root.toUTF8
    return some (s.latest, rootId ++ ":" ++ Mochi.BuildCache.sha256Hex text.toUTF8)
  catch _ => return none

private def unchanged (d : FilePath) (expected : String) : IO Bool := do
  if expected.isEmpty then return false
  let some (_, actual) ← sample d (← nowMs) | return false
  return actual == expected

/-- Hold the existing base file open and exclusively locked across the check
and the action. Never create a missing marker or wait behind another GC. -/
private def guarded (d : FilePath) (expected : String) (act : IO Bool) : IO Bool := do
  let marker := d / ".mochi/base"
  let .ok md ← marker.symlinkMetadata.toBaseIO | return false
  if md.type != .file then return false
  let .ok h ← (IO.FS.Handle.mk marker .read).toBaseIO | return false
  let .ok true ← h.tryLock.toBaseIO | return false
  try
    unless ← unchanged d expected do return false
    act
  finally h.unlock

/-- Recheck after rm admission, before dispatch. -/
def checkRemoval (path expected : String) : IO Unit := do
  unless ← unchanged path expected do
    throw (IO.userError "workspace changed during gc; refusing removal")

/-- Claim the name by a same-parent rename. Only the tree inside our private
directory may be deleted. A failed comparison, re-created name or uncertain
result leaves the tree for recovery. Never rename back over a concurrent writer. -/
private def quarantine (target : FilePath) (sameTarget : IO Bool) (verify : FilePath → IO Bool) : IO Bool := do
  let some parent := target.parent | return false
  let stem := (parent / ".mochi-gc-").toString
  let r ← IO.Process.output { cmd := ← systemTool "mktemp", args := #["-d", stem ++ "XXXXXXXXXX"] }
  let name := (r.stdout.dropEnd 1).toString
  if r.exitCode != 0 || !name.startsWith stem || name.length != stem.length + 10 then
    err s!"gc: cannot create private directory beside {target}\n"
    return false
  let box := FilePath.mk name
  -- A rescued build must stay excluded from future workspace walks.
  let moved := box / (if target.fileName == some ".lake" then ".lake" else "tree")
  -- An RPC or a previous output removal may have taken a long time.
  -- Refuse a reused path before moving it. Keep the post-rename check
  -- for the residual race between the identity read and the rename.
  unless (← sameTarget.toBaseIO).toOption == some true do
    try IO.FS.removeDir box catch _ => pure ()
    err s!"gc: target replaced or missing before rename: {target}\n"
    return false
  try
    IO.FS.rename target moved
  catch _ =>
    try IO.FS.removeDir box catch _ => pure ()
    err s!"gc: rename failed for {target}; check {moved}\n"
    return false
  -- No recursive cleanup in a finally block. A mismatch is a recovery copy.
  let checked ← (verify moved).toBaseIO
  let absent ← match ← target.symlinkMetadata.toBaseIO with
    | .error (.noFileOrDirectory ..) => pure true
    | _ => pure false
  unless checked.toOption == some true && absent do
    err s!"gc: changed or unverifiable {target}; preserved at {moved}\n"
    return false
  try
    IO.FS.removeDirAll moved
  catch _ =>
    err s!"gc: incomplete removal of {target}; check {moved}\n"
    return false
  try IO.FS.removeDir box catch _ => err s!"gc: check leftover directory {box}\n"
  return true

def removeWorkspace (target expected path : String) : IO Unit := do
  unless path == target do throw (IO.userError "unexpected gc removal path")
  let same : IO Bool := do
    let ids ← identity target #[]
    return expected.startsWith (Mochi.BuildCache.sha256Hex ids.toUTF8 ++ ":")
  unless ← quarantine target same (fun moved => unchanged moved expected) do
    throw (IO.userError "gc removal stopped")

/-- Build-output directories (`.lake`) under `d`. -/
partial def lakeDirs (d : FilePath) : IO (List FilePath) := do
  let mut acc := []
  for ent in ← d.readDir do
    if (← ent.path.symlinkMetadata).type == .dir then
      if ent.fileName == ".lake" then acc := acc ++ [ent.path]
      else if ent.fileName != ".mochi" && ent.fileName != ".git" then acc := acc ++ (← lakeDirs ent.path)
  return acc

/-- Moving a build changes its parent directory. Compare each detached build
separately, including the workspace, marker and build identities. -/
private def buildSample (d l : FilePath) (cutoff : Nat) : IO (Option String) := do
  try
    let md ← l.symlinkMetadata
    if md.type != .dir then return none
    let s ← scanTree l cutoff { latest := modifiedMs md }
    if s.latest > cutoff then return none
    let entries := String.join (s.entries.qsort (· < ·)).toList
    let stamp := Mochi.BuildCache.sha256Hex entries.toUTF8
    let ids ← identity d (#[l.toString] ++ s.lakes.qsort (· < ·)) true
    return some s!"{ids}{md.modified.sec}:{md.modified.nsec}:{stamp}"
  catch _ => return none

/-- The workspaces here: `ws/NAME` with a `.mochi/base`. -/
def localWorkspaces : IO (List String) := do
  let w : FilePath := "ws"
  if !(← w.isDir) then return []
  let mut ns := []
  for ent in ← w.readDir do
    if ← (ent.path / ".mochi" / "base").pathExists then ns := ns ++ [ent.fileName]
  return ns.mergeSort (· ≤ ·)

/-- `mochi workspace status NAME --json [--remote URL]`, by running this binary. -/
def statusOf (name : String) (remote : Option String) (timeout : Nat) : IO (Option Bool) := do
  let args := #["workspace", "status", name, "--json"] ++ (match remote with | some u => #["--remote", u] | none => #[])
  let env := #[("MOCHI_GC_STATUS_SECONDS", some (toString timeout))]
  let r ← IO.Process.output { cmd := (← IO.appPath).toString, args, env }
  if r.exitCode != 0 then return none
  match Forge.Json.parse r.stdout.trimAscii.toString.toList with
  | some j =>
    if Workspaces.strF j "workspace" != some name || Workspaces.numF j "exit" != some 0 then return none
    match Workspaces.field j "ok", Workspaces.field j "clean" with
    | some (.bool true), some (.bool c) => return some c
    | _, _ => return none
  | none => return none

/-- `mochi workspace rm NAME [--remote URL]` (the proved command: removes the
directory and records `workspace_rm`, so the store's list forgets it). -/
def rmWorkspace (name : String) (remote : Option String) (timeout : Nat) (expected : String) (discardUnlanded : Bool := false) : IO Bool := do
  let args := #["workspace", "rm", name] ++ (if discardUnlanded then #["--discard-unlanded"] else #[]) ++
    (match remote with | some u => #["--remote", u] | none => #[])
  let env := #[("MOCHI_GC_STATUS_SECONDS", some (toString timeout)), ("MOCHI_GC_EXPECT", some expected)]
  let r ← IO.Process.output { cmd := (← IO.appPath).toString, args, env }
  if r.exitCode != 0 then err r.stderr
  return r.exitCode == 0

structure GcOpts where
  idleDays : Nat := 7
  graceHours : Nat := 1
  statusTimeout : Nat := 30
  discard : Bool := false
  dryRun : Bool := false
  remote : Option String := none

def parseGc : List String → GcOpts → Option GcOpts
  | [], o => some o
  | "--idle" :: d :: r, o => d.toNat?.bind fun n => parseGc r { o with idleDays := n }
  | "--grace" :: h :: r, o => h.toNat?.bind fun n => parseGc r { o with graceHours := n }
  | "--status-timeout" :: t :: r, o => t.toNat?.bind fun n =>
    if n == 0 then none else parseGc r { o with statusTimeout := n }
  | "--discard-unlanded" :: r, o => parseGc r { o with discard := true }
  | "--dry-run" :: r, o => parseGc r { o with dryRun := true }
  | "--remote" :: u :: r, o => parseGc r { o with remote := some u }
  | _, _ => none

def gc (args : List String) : IO UInt32 := do
  let some o := parseGc args {} | do
    err "usage: mochi workspace gc [--idle DAYS] [--grace HOURS] [--status-timeout SECONDS] [--discard-unlanded] [--dry-run] [--remote URL]\n"; return 2
  let remote ← match o.remote with
    | some u => pure (some u)
    | none => do
      let f : FilePath := ".mochi/remote"
      if ← f.pathExists then pure (some (← IO.FS.readFile f).trimAscii.toString) else pure none
  let now ← nowMs
  let grace := o.graceHours * 3600000
  let idle := o.idleDays * 86400000
  let cutoff := now - min grace idle
  let mut freed := 0
  for n in ← localWorkspaces do
    let d : FilePath := FilePath.mk "ws" / n
    let some (latest, expected) ← sample d cutoff | do
      out s!"{n}: kept (could not determine last use)\n"
      continue
    let age := now - latest
    -- Neither status can authorize an action. In particular --idle can be zero.
    if latest > now || (age < grace && age < idle) then
      out s!"{n}: kept (recently used; status skipped)\n"
      continue
    let some clean ← statusOf n remote o.statusTimeout | do
      out s!"{n}: kept (status unavailable or timed out)\n"
      continue
    if clean && age < grace then
      out s!"{n}: kept (no edits, but used in the last {o.graceHours} h)\n"
    else if !clean && age < idle then
      out s!"{n}: kept (edits not on main; used {age / 3600000} h ago)\n"
    else if clean || o.discard then
      let (size, _) ← Cas.duApparent d
      -- Always recheck a clean candidate through guarded rm, even with --discard-unlanded.
      let ok ← guarded d expected do
        if o.dryRun then return true
        rmWorkspace n remote o.statusTimeout expected (!clean && o.discard)
      unless ok do
        out s!"{n}: busy, changed or removal failed (size excluded)\n"
        continue
      let why := if clean then "(no edits; everything in it is on main)"
        else s!"with its unlanded edits (idle {age / 86400000} days, --discard-unlanded)"
      out s!"{n}: {if o.dryRun then "would remove" else "removed"} {why} {showBytes size}\n"
      freed := freed + size
    else
      let ls ← lakeDirs d
      let mut b := 0
      for l in ls do b := b + (← Cas.duApparent l).1
      if b == 0 then out s!"{n}: kept (edits not on main, idle {age / 86400000} days; land them, or --discard-unlanded)\n"
      else
        let stamps ← ls.mapM fun l => buildSample d l (now - idle)
        let ok ← guarded d expected do
          if stamps.any Option.isNone then return false
          for l in ls, stamp in stamps do
            let some old := stamp | return false
            if o.dryRun then
              unless (← buildSample d l (now - idle)) == some old do return false
            else
              let same : IO Bool := do
                return old.startsWith (← identity d #[l.toString] true)
              let removed ← quarantine l same fun moved => do
                return (← buildSample d moved (now - idle)) == some old
              unless removed do return false
          return true
        unless ok do
          out s!"{n}: skipped remaining outputs (busy or changed during gc)\n"
          continue
        out s!"{n}: {if o.dryRun then "would remove" else "removed"} its build outputs {showBytes b} (edits not on main kept; idle {age / 86400000} days)\n"
        freed := freed + b
  out s!"workspace gc: {if o.dryRun then "would free" else "freed"} {showBytes freed} (apparent size; clones share blocks)\n"
  return 0

/-- Rows back from a published `workspaces.json`. -/
def rowsOfJ (j : Forge.Json.J) : List Workspaces.Row :=
  match Workspaces.field j "workspaces" with
  | some (.arr xs) => xs.filterMap fun x => do
    let n ← Workspaces.strF x "workspace"
    pure ⟨n, (Workspaces.numF x "created").getD 0, (Workspaces.numF x "last").getD 0,
      Workspaces.numF x "last_change", (Workspaces.numF x "lands").getD 0⟩
  | _ => []

def list (args : List String) : IO UInt32 := do
  let (json, args) := (args.contains "--json", args.filter (· != "--json"))
  let (remote, args) := match args.idxOf? "--remote" with
    | some i => (args[i + 1]?, (args.eraseIdx i).eraseIdx i)
    | none => (none, args)
  let idle ← match args with
    | [] => pure (some 7)
    | ["--idle", d] => pure d.toNat?
    | _ => pure none
  let some idle := idle | do err "usage: mochi workspace list [--idle DAYS] [--json] [--remote URL]\n"; return 2
  let rs ← match remote with
    | some u =>
      -- the server's list, published by the forge site after every landing
      let url := u ++ "/mochi/workspaces.json"
      let r ← IO.Process.output { cmd := "curl", args := #["-sfL", url] }
      match (if r.exitCode == 0 then Forge.Json.parse r.stdout.trimAscii.toString.toList else none) with
      | some j => pure (rowsOfJ j)
      | none =>
        err s!"error: no workspace list at {url} (the forge site publishes it after a landing)\n"
        return 1
    | none =>
      let f : FilePath := ".mochi/events.jsonl"
      pure (Workspaces.rows (← if ← f.pathExists then IO.FS.readFile f else pure ""))
  let now ← nowMs
  let st := (Workspaces.stale now (idle * 86400000) rs).map (·.name)
  if json then
    out ((String.ofList ((Forge.Json.J.obj [("now", .num now), ("idle_days", .num idle),
      ("workspaces", .arr (rs.map (Workspaces.Row.toJ now))),
      ("stale", .arr (st.map .str))]).enc)) ++ "\n")
  else
    for r in rs do
      out s!"{r.name}: last used {(now - r.last) / 3600000} h ago, {r.lands} landings{match r.lastChange with | some c => s!", last change {c}" | none => ""}{if st.contains r.name then "  STALE" else ""}\n"
    out s!"{rs.length} workspaces, {st.length} stale (unused for {idle} days)\n"
  return 0

def status : IO UInt32 := do
  let ws ← localWorkspaces
  let mut src := 0
  let mut lake := 0
  for n in ws do
    let d : FilePath := FilePath.mk "ws" / n
    let (all, _) ← Cas.duApparent d
    let mut b := 0
    for l in ← lakeDirs d do b := b + (← Cas.duApparent l).1
    out s!"  {n}: {showBytes (all - b)} files, {showBytes b} build outputs\n"
    src := src + (all - b); lake := lake + b
  let cdir ← Cas.cacheDir
  let (cache, nblobs) ← Cas.duApparent (cdir / "blobs")
  let free := (← Cas.freeBytes ".").toNat
  let fl ← floor
  out s!"workspaces: {ws.length}, {showBytes src} files, {showBytes lake} build outputs (apparent sizes: clones of the object cache share their blocks)\n"
  out s!"object cache {cdir}: {nblobs} blobs, {showBytes cache}\n"
  out s!"free here: {showBytes free}; floor for new workspaces: {if fl == 0 then "off" else showBytes fl}{if fl != 0 && free < fl then "  (BELOW THE FLOOR: run mochi workspace gc)" else ""}\n"
  return 0

end Mochi.Shell.Disk
