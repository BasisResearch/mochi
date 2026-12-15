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

/-- Newest modification time (ms) of anything under `d`, `.lake` included. -/
partial def newest (d : FilePath) : IO Nat := do
  let mut m := 0
  for ent in ← d.readDir do
    let md ← try some <$> ent.path.symlinkMetadata catch _ => pure none
    match md with
    | some md =>
      let t := md.modified.sec.toNat * 1000
      m := max m t
      if md.type == .dir then m := max m (← newest ent.path)
    | none => pure ()
  return m

/-- Build-output directories (`.lake`) under `d`. -/
partial def lakeDirs (d : FilePath) : IO (List FilePath) := do
  let mut acc := []
  for ent in ← d.readDir do
    if ← ent.path.isDir then
      if ent.fileName == ".lake" then acc := acc ++ [ent.path]
      else if ent.fileName != ".mochi" && ent.fileName != ".git" then acc := acc ++ (← lakeDirs ent.path)
  return acc

def nowMs : IO Nat := do return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

/-- The workspaces here: `ws/NAME` with a `.mochi/base`. -/
def localWorkspaces : IO (List String) := do
  let w : FilePath := "ws"
  if !(← w.isDir) then return []
  let mut ns := []
  for ent in ← w.readDir do
    if ← (ent.path / ".mochi" / "base").pathExists then ns := ns ++ [ent.fileName]
  return ns.mergeSort (· ≤ ·)

/-- `mochi workspace status NAME --json [--remote URL]`, by running this binary. -/
def statusOf (name : String) (remote : Option String) : IO (Option Bool) := do
  let args := #["workspace", "status", name, "--json"] ++ (match remote with | some u => #["--remote", u] | none => #[])
  let r ← IO.Process.output { cmd := (← IO.appPath).toString, args }
  match Forge.Json.parse r.stdout.trimAscii.toString.toList with
  | some j => match Workspaces.field j "ok", Workspaces.field j "clean" with
    | some (.bool true), some (.bool c) => return some c
    | _, _ => return none
  | none => return none

/-- `mochi workspace rm NAME [--remote URL]` (the proved command: removes the
directory and records `workspace_rm`, so the store's list forgets it). -/
def rmWorkspace (name : String) (remote : Option String) (discardUnlanded : Bool := false) : IO Bool := do
  let args := #["workspace", "rm", name] ++ (if discardUnlanded then #["--discard-unlanded"] else #[]) ++
    (match remote with | some u => #["--remote", u] | none => #[])
  let r ← IO.Process.output { cmd := (← IO.appPath).toString, args }
  if r.exitCode != 0 then err r.stderr
  return r.exitCode == 0

structure GcOpts where
  idleDays : Nat := 7
  graceHours : Nat := 1
  discard : Bool := false
  dryRun : Bool := false
  remote : Option String := none

def parseGc : List String → GcOpts → Option GcOpts
  | [], o => some o
  | "--idle" :: d :: r, o => d.toNat?.bind fun n => parseGc r { o with idleDays := n }
  | "--grace" :: h :: r, o => h.toNat?.bind fun n => parseGc r { o with graceHours := n }
  | "--discard-unlanded" :: r, o => parseGc r { o with discard := true }
  | "--dry-run" :: r, o => parseGc r { o with dryRun := true }
  | "--remote" :: u :: r, o => parseGc r { o with remote := some u }
  | _, _ => none

def gc (args : List String) : IO UInt32 := do
  let some o := parseGc args {} | do
    err "usage: mochi workspace gc [--idle DAYS] [--grace HOURS] [--discard-unlanded] [--dry-run] [--remote URL]\n"; return 2
  let remote ← match o.remote with
    | some u => pure (some u)
    | none => do
      let f : FilePath := ".mochi/remote"
      if ← f.pathExists then pure (some (← IO.FS.readFile f).trimAscii.toString) else pure none
  let now ← nowMs
  let mut freed := 0
  for n in ← localWorkspaces do
    let d : FilePath := FilePath.mk "ws" / n
    let age := now - (← newest d)
    let (size, _) ← Cas.duApparent d
    match ← statusOf n remote with
    | none => out s!"{n}: kept (its status could not be read)\n"
    | some true =>
      if age ≥ o.graceHours * 3600000 then
        out s!"{n}: {if o.dryRun then "would remove" else "removed"} (no edits; everything in it is on main) {showBytes size}\n"
        unless o.dryRun do discard <| rmWorkspace n remote
        freed := freed + size
      else out s!"{n}: kept (no edits, but used in the last {o.graceHours} h)\n"
    | some false =>
      if age < o.idleDays * 86400000 then out s!"{n}: kept (edits not on main; used {age / 3600000} h ago)\n"
      else if o.discard then
        out s!"{n}: {if o.dryRun then "would remove" else "removed"} with its unlanded edits (idle {age / 86400000} days, --discard-unlanded) {showBytes size}\n"
        unless o.dryRun do discard <| rmWorkspace n remote true
        freed := freed + size
      else
        let ls ← lakeDirs d
        let mut b := 0
        for l in ls do b := b + (← Cas.duApparent l).1
        if b == 0 then out s!"{n}: kept (edits not on main, idle {age / 86400000} days; land them, or --discard-unlanded)\n"
        else
          out s!"{n}: {if o.dryRun then "would remove" else "removed"} its build outputs {showBytes b} (edits not on main kept; idle {age / 86400000} days)\n"
          unless o.dryRun do for l in ls do IO.FS.removeDirAll l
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
