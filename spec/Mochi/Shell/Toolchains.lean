import Mochi.BuildCache.Multi
import Mochi.Shell.BuildCache
import Mochi.Shell.Disk

/-!
# `mochi toolchain status | gc` (C29; trusted shell, `docs/TCB.md`, `docs/multi-lean.md`)

elan keeps one copy of each Lean toolchain per machine (`$ELAN_HOME/toolchains`, default
`~/.elan`), shared by every workspace; nothing in Mochi copies a toolchain. This command
says which toolchains are there, how big, when last used (the log `mochi build-cache`
and `mochi land` write, else the directory's modification time), and which are in use:
named by a `lean-toolchain` file under the roots (default `.`, four levels down, skipping
`.lake`, `.git` and `.mochi`). `gc --budget SIZE` removes the unused ones least recently
used first until the rest fit (`toolchainGc`: proved never to remove one in use,
`toolchainGc_inUse`; least recently used first, `toolchainGc_order`; within budget unless
the ones in use alone are not, `toolchainGc_budget`). A removed toolchain comes back with
elan on its next use (a download of about 3 GB).
-/

namespace Mochi.Shell.Toolchains

open System Mochi.BuildCache

def elanHome : IO FilePath := do
  if let some d := ← IO.getEnv "ELAN_HOME" then if !d.isEmpty then return d
  return FilePath.mk ((← IO.getEnv "HOME").getD "/tmp") / ".elan"

/-- elan's directory name for a toolchain: `leanprover/lean4:v4.34.1` ↦
`leanprover--lean4---v4.34.1`. -/
def dirName (tc : String) : String := (tc.replace "/" "--").replace ":" "---"

/-- Every `lean-toolchain` under `d`, `depth` levels down. -/
partial def toolchainFiles (d : FilePath) (depth : Nat) : IO (List FilePath) := do
  let mut acc := []
  if ← (d / "lean-toolchain").pathExists then acc := [d / "lean-toolchain"]
  if depth == 0 then return acc
  let ents ← try d.readDir catch _ => pure #[]
  for e in ents do
    let n := e.fileName
    if n == ".lake" || n == ".git" || n == ".mochi" || n == "node_modules" then continue
    if (← try e.path.isDir catch _ => pure false) then acc := acc ++ (← toolchainFiles e.path (depth - 1))
  return acc

/-- The toolchains in use under `roots`, as elan directory names. -/
def inUse (roots : List FilePath) : IO (Std.HashSet String) := do
  let mut s : Std.HashSet String := {}
  for r in roots do
    for f in ← toolchainFiles r 4 do
      let tc := (← try IO.FS.readFile f catch _ => pure "").trimAscii.toString
      if !tc.isEmpty then s := s.insert (dirName tc)
  return s

def scan (roots : List FilePath) : IO (List Toolchain × FilePath) := do
  let dir := (← elanHome) / "toolchains"
  let inuse ← inUse roots
  let log ← Shell.BuildCache.readUsed (← Shell.BuildCache.toolchainLog)
  let mut ts := #[]
  for e in ← (try dir.readDir catch _ => pure #[]) do
    if !(← e.path.isDir) then continue
    let (sz, _) ← Shell.Cas.duApparent e.path
    let mt ← try pure ((← e.path.metadata).modified.sec.toNat * 1000) catch _ => pure 0
    -- the log names toolchains as `lean-toolchain` files do
    let used := log.toList.foldl (fun m (k, t) => if dirName k == e.fileName then max m t else m) mt
    ts := ts.push { name := e.fileName, size := sz, used, inUse := inuse.contains e.fileName }
  return ((ts.qsort fun a b => a.name < b.name).toList, dir)

def say (s : String) : IO Unit := do (← IO.getStdout).putStr s

def show1 (t : Toolchain) : String :=
  s!"  {t.name}: {Shell.Disk.showBytes t.size}{if t.inUse then ", in use" else ""}\n"

def status (roots : List FilePath) : IO UInt32 := do
  let (ts, dir) ← scan roots
  say s!"toolchains in {dir}: {ts.length}, {Shell.Disk.showBytes (ts.foldl (· + ·.size) 0)}\n"
  for t in ts do say (show1 t)
  return 0

def gcCmd (roots : List FilePath) (budget : Nat) (dry : Bool) : IO UInt32 := do
  let (ts, dir) ← scan roots
  let (kept, removed) := toolchainGc budget ts
  for t in removed do
    say s!"{if dry then "would remove" else "removing"} {t.name} ({Shell.Disk.showBytes t.size})\n"
    -- `toolchainGc_removed`: only unused toolchains are here
    if !dry && !t.inUse then
      try IO.FS.removeDirAll (dir / t.name) catch e => say s!"  failed: {e}\n"
  say s!"toolchain gc{if dry then " (dry run)" else ""}: kept {kept.length} ({Shell.Disk.showBytes (kept.foldl (· + ·.size) 0)}, budget {Shell.Disk.showBytes budget}), removed {removed.length}\n"
  return 0

/-- C29: the `leanfacts` to run for workspace `d`, and its environment. `leanfacts`
reads `.olean` files, which only the Lean that wrote them reads, so it must be built
with the workspace's Lean. `MOCHI_LEANFACTS` names either one binary (used as is) or a
directory of builds per toolchain, `DIR/<lean --githash>/leanfacts`, from which the one
for the workspace's Lean is picked (`pickFor`, proved to pick only a build for that
toolchain); if there is none the check does not run, and says so. The Lean is the one
elan resolves in the workspace's Lake package (`d`, else `d/spec`); its prefix is passed
as `LEAN_SYSROOT` (unless set), so `leanfacts`, which runs in the store's directory,
never falls back to elan's default toolchain. -/
def leanfactsFor (lf d : String) : IO (Option (String × Array (String × Option String))) := do
  let err ← IO.getStderr
  let pkg ← if ← System.FilePath.pathExists (d ++ "/lean-toolchain") then pure d
    else if ← System.FilePath.pathExists (d ++ "/spec/lean-toolchain") then pure (d ++ "/spec") else pure d
  let tc ← Mochi.Shell.BuildCache.toolchainOf pkg
  Mochi.Shell.BuildCache.noteUsed (← Mochi.Shell.BuildCache.toolchainLog)
    [← Mochi.Shell.BuildCache.toolchainName pkg]
  let pre ← if !(← Mochi.Shell.BuildCache.wouldNotDownload pkg) then pure none else try
      let r ← IO.Process.output { cmd := "lean", args := #["--print-prefix"], cwd := some pkg }
      pure (if r.exitCode == 0 then some r.stdout.trimAscii.toString else none)
    catch _ => pure none
  let sysroot ← match ← IO.getEnv "LEAN_SYSROOT" with
    | some s => pure (some s)
    | none => pure pre
  if ← System.FilePath.isDir lf then
    let some h := tc | do
      err.putStr s!"mochi: statement check: no Lean resolves in {pkg}; not run\n"; return none
    let mut builtFor : List (String × String) := []
    for e in ← System.FilePath.readDir lf do
      if ← System.FilePath.pathExists (e.path / "leanfacts") then
        builtFor := builtFor ++ [(e.fileName, (e.path / "leanfacts").toString)]
    match pickFor h builtFor with
    | some p => return some (p, #[("LEAN_SYSROOT", pre)])
    | none =>
      err.putStr s!"mochi: statement check: no leanfacts built for this workspace's Lean ({h}) in {lf}; not run (build one: tools/leanfacts_for.sh)\n"
      return none
  return some (lf, #[("LEAN_SYSROOT", sysroot)])

/-- `mochi toolchain leanfacts WS`: which `leanfacts` `mochi land` would run for `WS`. -/
def whichLeanfacts (d : String) : IO UInt32 := do
  let some lf ← IO.getEnv "MOCHI_LEANFACTS" | say "MOCHI_LEANFACTS is not set: no statement check\n"; return 0
  match ← leanfactsFor lf d with
  | some (p, env) => say s!"{p} (LEAN_SYSROOT={(env.toList.lookup "LEAN_SYSROOT").join.getD "unset"})\n"; return 0
  | none => return 1

def usage : String :=
  "usage: mochi toolchain status [--root DIR]... | toolchain gc --budget SIZE[K|M|G] [--root DIR]... [--dry-run] | toolchain leanfacts WS\n"

def main (args : List String) : IO UInt32 := do
  let rec go : List String → List FilePath → Option Nat → Bool → Option (List FilePath × Option Nat × Bool)
    | [], r, b, d => some (r, b, d)
    | "--root" :: v :: rest, r, b, d => go rest (r ++ [FilePath.mk v]) b d
    | "--budget" :: v :: rest, r, _, d => (Shell.BuildCache.parseBytes v).bind fun b => go rest r (some b) d
    | "--dry-run" :: rest, r, b, _ => go rest r b true
    | _, _, _, _ => none
  match args with
  | ["leanfacts", d] => whichLeanfacts d
  | "status" :: rest =>
    match go rest [] none false with
    | some (r, _, _) => status (if r.isEmpty then ["."] else r)
    | none => (← IO.getStderr).putStr usage; return 2
  | "gc" :: rest =>
    match go rest [] none false with
    | some (r, some b, d) => gcCmd (if r.isEmpty then ["."] else r) b d
    | _ => (← IO.getStderr).putStr usage; return 2
  | _ => (← IO.getStderr).putStr usage; return 2

end Mochi.Shell.Toolchains
