import Mochi.BuildCache.Core
import Mochi.BuildCache.Multi
import Mochi.BuildCache.Consistent
import Mochi.Shell.Cas
import Std.Time
import Mochi.Remote.Upgrade
import Mochi.Shell.Telemetry

/-!
# `mochi build-cache`: the shell (C15a, trusted; `docs/TCB.md`)

Reads files, hashes them, runs `lake` and `curl`, writes files. Every decision about
which cached files to use is the core's (`Mochi.BuildCache.plan`, proved sound in
`Mochi.BuildCache.Proof`).

A cache is a directory (or the same tree served over HTTP):
`index` (one record per line, append-only) and `blobs/HH/HASH` (file bytes by SHA-256).

Every `get` also reads the machine's own cache (`Cas.cacheDir`, the per-machine
object cache): its index is added to the source's (the plan is sound for any index
text, `get_sound`), blobs come from it first, fetched blobs are kept in it, and each
output is placed by a copy-on-write clone of its checked blob (`Cas.placeBlob`), so
workspaces share build outputs instead of copying them. `put` adds outputs to a cache
by cloning them (`Cas.putFile`); with no `--dir` it adds them to the machine's cache.

Multi-Lean (C29, `docs/multi-lean.md`): every step records `@toolchain`, the
`lean --githash` of the Lean that builds the package (`withToolchain`); the packages under
`.lake/packages` (Mathlib and the like) are one step each (`pkgSteps`), recording every
package's checked-out revision (`@pin/P`); `get` and `put` log when each key was used
(`used`), and `gc` keeps the most recently used entries within a budget (`Multi.gc`).
-/

namespace Mochi.Shell.BuildCache

open Mochi.BuildCache System

/-- The files every build step reads besides sources (when present). -/
def envFiles : List String := ["lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"]

def defaultUrl : String := "https://mochi.kirancodes.me/build-cache"

/-- Relative paths of the regular files under `root/rel`, skipping dot-directories. -/
partial def walkRel (root : FilePath) (rel : String) : IO (Array String) := do
  let dir := if rel.isEmpty then root else root / rel
  let mut out := #[]
  for ent in ← dir.readDir do
    let r := if rel.isEmpty then ent.fileName else rel ++ "/" ++ ent.fileName
    if (← ent.path.isDir) then
      unless ent.fileName.startsWith "." do out := out ++ (← walkRel root r)
    else out := out.push r
  return out

def hashFile (f : FilePath) : IO String := return sha256Hex (← IO.FS.readBinFile f)

/-- Hash many files on the task pool (the hashing is the verified SHA-256; only the
scheduling is here). -/
def hashFiles (fs : Array FilePath) : IO (Array String) := do
  let ts ← fs.mapM fun f => IO.asTask (hashFile f)
  ts.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- False when asking `lean` in `root` would make elan download a toolchain (~3 GB): the
`lean` on `PATH` is elan's proxy, `ELAN_TOOLCHAIN` is unset, and the toolchain the
package's `lean-toolchain` names (`owner/repo:version`) is not installed. Mochi never
installs a toolchain as a side effect; `lake build` (or `elan toolchain install`) does. -/
def wouldNotDownload (root : FilePath) : IO Bool := do
  if (← IO.getEnv "ELAN_TOOLCHAIN").isSome then return true
  let home : FilePath ← match ← IO.getEnv "ELAN_HOME" with
    | some d => pure d
    | none => pure (FilePath.mk ((← IO.getEnv "HOME").getD "/tmp") / ".elan")
  let path := ((← IO.getEnv "PATH").getD "").splitOn ":"
  let mut lean? : Option FilePath := none
  for d in path do
    if lean?.isNone && !d.isEmpty then
      if ← (FilePath.mk d / "lean").pathExists then lean? := some (FilePath.mk d / "lean")
  let some lean := lean? | return true
  if lean.toString != (home / "bin" / "lean").toString then return true
  let tc := (← try IO.FS.readFile (root / "lean-toolchain") catch _ => pure "").trimAscii.toString
  if !(tc.contains ':') then return true   -- an alias (`stable`): only elan can say
  return ← (home / "toolchains" / ((tc.replace "/" "--").replace ":" "---")).isDir

/-- The `lean --githash` of the Lean that builds the package at `root` (elan resolves
its `lean-toolchain`); none if `lean` cannot say. -/
def toolchainOf (root : FilePath) : IO (Option String) := do
  unless ← wouldNotDownload root do return none
  let r ← try IO.Process.output { cmd := "lean", args := #["--githash"], cwd := some root }
    catch _ => return none
  let h := r.stdout.trimAscii.toString
  let hex := h.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  return if r.exitCode == 0 && h.length == 40 && hex then some h else none

/-- The packages checked out under `.lake/packages`, with their `git rev-parse HEAD`. -/
def pinsOf (root : FilePath) : IO (List (String × String)) := do
  let d := root / ".lake" / "packages"
  if !(← d.isDir) then return []
  let mut out := #[]
  for ent in ← d.readDir do
    if !(← ent.path.isDir) || ent.fileName.startsWith "." then continue
    let r ← try IO.Process.output { cmd := "git", args := #["-C", ent.path.toString, "rev-parse", "HEAD"] }
      catch _ => continue
    let h := r.stdout.trimAscii.toString
    if r.exitCode == 0 && h.length == 40 && !(ent.fileName.any Char.isWhitespace) then
      out := out.push (ent.fileName, h)
  return (out.qsort fun a b => a.1 < b.1).toList

/-- A path from an index, relative and without `..` (any other is never written). -/
def safeRel (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "/" && (p.splitOn "/").all fun c => !c.isEmpty && c != "." && c != ".."

/-- Where an output recorded at `p` lives: `@pkg/P/X` in package `P`'s build directory,
anything else in the package's own `.lake/build`. -/
def outPath (root : FilePath) (p : String) : Option FilePath :=
  if p.startsWith "@pkg/" then
    match ((p.drop 5).toString.splitOn "/") with
    | pkg :: rest@(_ :: _) =>
      let x := "/".intercalate rest
      if safeRel pkg && safeRel x then some (root / ".lake" / "packages" / pkg / ".lake" / "build" / x) else none
    | _ => none
  else if safeRel p then some (root / ".lake" / "build" / p) else none

/-- The workspace: SHA-256 of each `.lean` source and env file, `@platform`, and, when
`lean` can say, `@toolchain` and each package's `@pin/P`. -/
def workspace (root : FilePath) : IO (Std.HashMap String String × List (String × String) × List (String × String)) := do
  let ps := (← walkRel root "").filter (·.endsWith ".lean")
  let srcs := ps.zip (← hashFiles (ps.map fun (p : String) => root / p))
  let mut env := #[]
  for f in envFiles do
    if ← (root / f).pathExists then env := env.push (f, ← hashFile (root / f))
  let tc := (← toolchainOf root).toList.map fun h => (toolchainIn, h)
  let pins := (← pinsOf root).map fun (n, r) => (pinIn n, r)
  let m : Std.HashMap String String := Std.HashMap.ofList (srcs.toList ++ env.toList ++
    [("@platform", System.Platform.target)] ++ tc ++ pins)
  return (m, srcs.toList, env.toList)

/-- The toolchain named by the package's `lean-toolchain` (for the toolchain log). -/
def toolchainName (root : FilePath) : IO String := do
  try return (← IO.FS.readFile (root / "lean-toolchain")).trimAscii.toString catch _ => return ""

/-- Note that keys (or toolchains) were used now: one `NAME MS` line each. -/
def noteUsed (f : FilePath) (names : List String) : IO _root_.Unit := do
  if names.isEmpty then return
  try
    if let some d := f.parent then IO.FS.createDirAll d
    let wall := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat
    let h ← IO.FS.Handle.mk f .append
    h.putStr (String.join (names.map fun n => s!"{n} {wall}\n"))
    h.flush
  catch _ => pure ()

/-- Where toolchain use is logged: beside the machine's object cache. -/
def toolchainLog : IO FilePath := do return (← Cas.cacheDir).parent.getD "." / "toolchains-used"

def blobRel (h : String) : String := s!"blobs/{(h.take 2).toString}/{h}"

inductive Source where
  | dir (d : FilePath)
  | url (u : String)

def say (s : String) : IO _root_.Unit := do (← IO.getStdout).putStr s; (← IO.getStdout).flush
def warn (s : String) : IO _root_.Unit := do (← IO.getStderr).putStr s

/-- Write bytes through a temporary file and a rename, so a reader never sees half. -/
def writeAtomic (f : FilePath) (b : ByteArray) : IO _root_.Unit := do
  if let some d := f.parent then IO.FS.createDirAll d
  let tmp : FilePath := f.toString ++ s!".tmp{← IO.Process.getPID}"
  IO.FS.writeBinFile tmp b
  IO.FS.rename tmp f

def curlTo (url : String) (out : FilePath) : IO Bool := do
  let r ← IO.Process.output { cmd := "curl", args := #["-q", "-sfL", "--max-time", "300", "--compressed", "-o", out.toString, url] }
  return r.exitCode == 0

def fetchIndex : Source → IO String
  | .dir d => do
    let f := d / "index"
    if ← f.pathExists then IO.FS.readFile f else return ""
  | .url u => do
    let tmp : FilePath := s!"/tmp/mochi-bc-index-{← IO.Process.getPID}"
    let ok ← curlTo (u ++ "/index") tmp
    if !ok then warn s!"build-cache: no index at {u}/index\n"; return ""
    let s ← IO.FS.readFile tmp
    IO.FS.removeFile tmp
    return s

/-- Fetch blobs by hash into a map (dir: read; url: one parallel curl). -/
def fetchBlobs (src : Source) (hs : List String) : IO (Std.HashMap String ByteArray) := do
  match src with
  | .dir d =>
    let mut m := {}
    for h in hs do
      let f := d / blobRel h
      if ← f.pathExists then m := m.insert h (← IO.FS.readBinFile f)
    return m
  | .url u =>
    if hs.isEmpty then return {}
    let tmp : FilePath := s!"/tmp/mochi-bc-{← IO.Process.getPID}"
    IO.FS.createDirAll tmp
    let cfg := String.join (hs.map fun h => s!"url = \"{u}/{blobRel h}\"\noutput = \"{tmp / h}\"\n")
    IO.FS.writeFile (tmp / "curl.cfg") cfg
    let _ ← IO.Process.output { cmd := "curl", args := #["-sfL", "--compressed", "--parallel",
      "--parallel-max", "32", "-K", (tmp / "curl.cfg").toString] }
    let mut m := {}
    for h in hs do
      let f := tmp / h
      if ← f.pathExists then m := m.insert h (← IO.FS.readBinFile f)
    IO.FS.removeDirAll tmp
    return m

/-- A URL's text, if `curl` fetches it. -/
def curlText (url : String) : IO (Option String) := do
  try
    let r ← IO.Process.output { cmd := "curl", args := #["-sfL", url] }
    return if r.exitCode == 0 then some r.stdout else none
  catch _ => return none

/-- A blob of the machine's cache whose bytes hash to `h`, if there is one (checked). -/
def localBlob (mine : FilePath) (h : String) : IO Bool := do
  let f := Cas.blobPath mine h
  if !(← f.pathExists) then return false
  return blobOk h (← IO.FS.readBinFile f)

/-- `mochi build-cache get`: fill `.lake/build` from the cache. -/
def get (src : Source) : IO UInt32 := do
  let root : FilePath := "."
  unless ← (root / "lean-toolchain").pathExists do
    warn "error: run in a Lake package (no lean-toolchain here)\n"; return 1
  let t0 ← IO.monoMsNow
  let (m, _, _) ← workspace root
  let mine ← Cas.cacheDir
  let sameDir := match src with | .dir d => d.toString == mine.toString | .url _ => false
  let srcText ← if sameDir then pure "" else fetchIndex src
  let text := (← fetchIndex (.dir mine)) ++ srcText
  let idx := keyed (decodeIndex text)
  -- `tcPlan`: with a known Lean, only entries recorded under one (`tcPlan_toolchain`);
  -- without, the plain plan (`tcPlan_none`, so `get_sound`)
  let (good, pl) := tcPlan (fun p => m[p]?) idx
  if m[toolchainIn]?.isNone then
    warn "build-cache get: `lean --githash` gave no toolchain here; entries recorded with one are not used\n"
  -- outputs at a path that is not a safe relative path are never written
  let pl := pl.filter fun (p, _) => (outPath root p).isSome
  let dst : String → FilePath := fun p => (outPath root p).getD (root / ".lake" / "build" / "_")
  let mut have_ := #[]
  for (p, h) in pl do
    if ← (dst p).pathExists then have_ := have_.push (p, h)
  let hs ← hashFiles (have_.map fun (p, _) => dst p)
  let present : Std.HashSet String := Std.HashSet.ofList
    ((have_.zip hs).toList.filterMap fun ((p, h), h') => if h == h' then some p else none)
  let need := pl.toArray.filter fun (p, _) => !present.contains p
  -- blobs: the machine's cache first (checked), then the source; fetched ones are kept
  let want := (need.toList.map (·.2)).eraseDups
  let inLocal ← want.toArray.mapM fun h => IO.asTask (localBlob mine h)
  let mut missing := #[]
  for (h, t) in want.zip inLocal.toList do
    unless ← IO.ofExcept (← IO.wait t) do missing := missing.push h
  let mut fromSrc := 0
  match src with
  | .dir d =>
    for h in missing do
      let f := d / blobRel h
      if ← f.pathExists then
        if ← Cas.putFile mine f h then fromSrc := fromSrc + 1
  | .url _ =>
    let blobs ← fetchBlobs src missing.toList
    for h in missing do
      if let some b := blobs[h]? then
        if blobOk h b then
          if (← Cas.putBytes mine b).isSome then fromSrc := fromSrc + 1
  -- place every output from its checked blob: a clone (or, for outputs Lean replaces,
  -- a hard link where the file system cannot clone), else a written copy
  let places ← need.mapM fun (p, h) => IO.asTask (do
    let f := Cas.blobPath mine h
    if !(← f.pathExists) then return false
    let b ← IO.FS.readBinFile f
    if !(blobOk h b) then return false
    if ← (try Cas.placeBlob f (dst p) (Cas.linkSafe p) catch _ => pure false) then return true
    writeAtomic (dst p) b; return true)
  let mut wrote := 0
  let mut bad := 0
  for t in places do
    if (← IO.ofExcept (← IO.wait t)) then wrote := wrote + 1 else bad := bad + 1
  noteUsed (mine / "used") good.toList
  noteUsed (← toolchainLog) [← toolchainName root]
  let t1 ← IO.monoMsNow
  Mochi.Shell.Telemetry.put "cache" (if good.isEmpty then 0 else 1)
  if good.isEmpty && !idx.isEmpty then
    let ws : WS := fun p => m[p]?
    let tcIdx := if m[toolchainIn]?.isSome then tcOnly idx else idx
    let why := ", ".intercalate ((missCounts ws tcIdx).map fun (c, n) => s!"{n} on {c}")
    warn s!"build-cache get: no entry matches this workspace ({tcIdx.length} considered; inputs that differ: {why})\n"
    if Mochi.buildChange != 0 then
      if let .url u := src then
        let remote := if u.endsWith "/build-cache" then (u.dropEnd 12).toString else u
        if let some v := Mochi.Remote.parseVersion ((← Mochi.Shell.BuildCache.curlText
            (Mochi.Remote.versionUrl remote)).getD "") then
          if let some b := Mochi.Remote.parseBuild ((← curlText (Mochi.Remote.headUrl remote v)).getD "") then
            if Mochi.buildChange < b then
              warn s!"build-cache get: this client is build {Mochi.buildChange}; {remote} publishes build {b}, whose cache entries an older client may not match: run `mochi upgrade`\n"
  say s!"build-cache get: {idx.length} records, {good.size} valid; {pl.length} files planned, {pl.length - need.size} already present, {wrote} placed ({fromSrc} blobs fetched into {mine}), {bad} missing or corrupt ({t1 - t0} ms)\n"
  return if bad == 0 then 0 else 1

/-- `mochi build-cache put`: rebuild what is already built (so every output is fresh),
then add its outputs to the cache. -/
def put (dir : FilePath) (build : Bool) : IO UInt32 := do
  let root : FilePath := "."
  unless ← (root / "lean-toolchain").pathExists do
    warn "error: run in a Lake package (no lean-toolchain here)\n"; return 1
  let t0 ← IO.monoMsNow
  let (_, srcs0, _) ← workspace root
  let lib := root / ".lake" / "build" / "lib" / "lean"
  let ir := root / ".lake" / "build" / "ir"
  -- the modules already built, and those with objects
  let mut targets := #[]
  for (p, _) in srcs0 do
    let stem := (p.dropEnd 5).toString
    let some mname := modOfPath p | continue
    if ← (lib / (stem ++ ".trace")).pathExists then targets := targets.push s!"+{mname}"
    if ← (ir / (stem ++ ".c.o.export")).pathExists then targets := targets.push s!"+{mname}:o.export"
  if build && !targets.isEmpty then
    let r ← IO.Process.output { cmd := "lake", args := #["build"] ++ targets }
    if r.exitCode != 0 then
      warn (r.stdout ++ r.stderr)
      warn "error: lake build failed; nothing added to the cache\n"; return 1
  -- hash again after the build: sources must not change under us
  let (_, srcs, env) ← workspace root
  if srcs != srcs0 then warn "error: sources changed during the build; nothing added\n"; return 1
  let bad := (srcs.map (·.1)).filter fun p => p.any Char.isWhitespace
  unless bad.isEmpty do warn s!"error: paths with whitespace: {bad}\n"; return 1
  let mut ops := #[]
  for base in ["lib/lean", "ir"] do
    let d := root / ".lake" / "build" / base
    if ← d.pathExists then
      for p in ← walkRel d "" do
        if (classify (base ++ "/" ++ p)).isSome && !(p.any Char.isWhitespace) then
          ops := ops.push (base ++ "/" ++ p)
  let outs := ops.zip (← hashFiles (ops.map fun (p : String) => root / ".lake" / "build" / p))
  let mut srcText : Std.HashMap String String := {}
  for (p, _) in srcs do srcText := srcText.insert p (← IO.FS.readFile (root / p))
  let some tc ← toolchainOf root | do
    warn "error: `lean --githash` gave no toolchain here; nothing added (entries are keyed by the Lean that built them)\n"; return 1
  let us0 := withToolchain tc (units srcs env System.Platform.target (fun p => importsOf (srcText.getD p "")) outs.toList)
  -- dependency packages: only when Lake reports every default target up to date
  let pins ← pinsOf root
  let mut pkgOuts := #[]
  if !pins.isEmpty then
    let r ← IO.Process.output { cmd := "lake", args := #["build", "--no-build"], cwd := some root }
    if r.exitCode != 0 then
      warn "build-cache put: `lake build --no-build` says something is out of date; packages not added\n"
    else
      for (pkg, _) in pins do
        let b := root / ".lake" / "packages" / pkg / ".lake" / "build"
        let mut ps := #[]
        for base in ["lib/lean", "ir"] do
          if ← (b / base).pathExists then
            for q in ← walkRel (b / base) "" do
              let rel := base ++ "/" ++ q
              if (classify rel).isSome && !(rel.any Char.isWhitespace) then ps := ps.push rel
        if ps.isEmpty then continue
        pkgOuts := pkgOuts.push (pkg, (ps.zip (← hashFiles (ps.map fun (q : String) => b / q))).toList)
  let us := us0 ++ pkgSteps tc System.Platform.target pins pkgOuts.toList
  IO.FS.createDirAll dir
  let lockH ← IO.FS.Handle.mk (dir / "lock") .append
  lockH.lock
  let old := decodeIndex (← fetchIndex (.dir dir))
  -- C15a-R1: no record built on outputs other than the ones the cache serves
  let new := putAppendC old us
  let all := putAll us
  let left := all.length - (keptC old all).length
  let mut blobs := 0
  let mut bytes := 0
  for (_, e) in new do
    for (p, h) in e.outs do
      let f := dir / blobRel h
      unless ← f.pathExists do
        -- a clone of the output (no copy), checked against the hash recorded
        let some src := outPath root p | lockH.unlock; warn s!"error: unsafe path {p}\n"; return 1
        if !(← Cas.putFile dir src h) then lockH.unlock; warn s!"error: {p} changed during put\n"; return 1
        blobs := blobs + 1; bytes := bytes + (← src.metadata).byteSize.toNat
  let h ← IO.FS.Handle.mk (dir / "index") .append
  h.putStr (String.join (new.map fun (k, e) => encodeEntry k e))
  h.flush
  lockH.unlock
  noteUsed (dir / "used") ((putRecords us.length us [] []).map (·.1))
  noteUsed (← toolchainLog) [← toolchainName root]
  let t1 ← IO.monoMsNow
  say s!"build-cache put: {us.length} build steps ({pkgOuts.size} packages), {new.length} new records, {blobs} new blobs ({bytes / 1000000} MB) ({t1 - t0} ms)\n"
  if left > 0 then
    say s!"build-cache put: {left} build steps left out: the cache has their modules (or a module they import) with other outputs (a build not started from the cache; run `mochi build-cache get` before building, then put again)\n"
  return 0

/-- `NAME MS` lines: the latest time per name. -/
def readUsed (f : FilePath) : IO (Std.HashMap String Nat) := do
  if !(← f.pathExists) then return {}
  let mut m : Std.HashMap String Nat := {}
  for l in (← IO.FS.readFile f).splitOn "\n" do
    match l.splitOn " " with
    | [k, t] => if let some t := t.toNat? then m := m.insert k (max t (m.getD k 0))
    | _ => pure ()
  return m

/-- `K`/`M`/`G` suffixed sizes. -/
def parseBytes (s : String) : Option Nat :=
  let (num, mul) :=
    if s.endsWith "G" then ((s.dropEnd 1).toString, 1024 * 1024 * 1024)
    else if s.endsWith "M" then ((s.dropEnd 1).toString, 1024 * 1024)
    else if s.endsWith "K" then ((s.dropEnd 1).toString, 1024)
    else (s, 1)
  num.toNat?.map (· * mul)

def mb (n : Nat) : String := s!"{n / 1000000} MB"

/-- `mochi build-cache gc --budget SIZE`: keep the entries `Multi.gc` keeps (pinned: used
in the last `pinHours`; then most recently used while their blobs fit), rewrite the
index, and delete the blobs of the dropped entries that no kept entry names. Blobs that
no entry names (the workspace files of `docs/disk.md`) are left alone. -/
def gcCmd (dir : FilePath) (budget pinHours : Nat) (dry : Bool) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  if !(← (dir / "index").pathExists) then say s!"build-cache gc: no index in {dir}\n"; return 0
  let lockH ← IO.FS.Handle.mk (dir / "lock") .append
  lockH.lock
  let idx := keyed (decodeIndex (← IO.FS.readFile (dir / "index")))
  let used ← readUsed (dir / "used")
  let named := ((idx.flatMap fun r => r.2.outs.map (·.2)).eraseDups)
  let mut sizes : Std.HashMap String Nat := {}
  for h in named do
    let f := Cas.blobPath dir h
    let sz ← try pure (← f.metadata).byteSize.toNat catch _ => pure 0
    sizes := sizes.insert h sz
  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat
  let pinMs := pinHours * 3600 * 1000
  let g : GcIn := { used := fun k => used.getD k 0, size := fun h => sizes.getD h 0,
                    pinned := fun k => decide (now ≤ used.getD k 0 + pinMs), budget }
  let (idx', keep) := gc g idx
  let keepS : Std.HashSet String := Std.HashSet.ofList keep
  let drop := named.filter fun h => !keepS.contains h
  let freed := drop.foldl (fun n h => n + sizes.getD h 0) 0
  let kept := keep.eraseDups.foldl (fun n h => n + sizes.getD h 0) 0
  let before := named.foldl (fun n h => n + sizes.getD h 0) 0
  if !dry then
    writeAtomic (dir / "index") (String.join (idx'.map fun (k, e) => encodeEntry k e)).toUTF8
    let keys' : Std.HashSet String := Std.HashSet.ofList (idx'.map (·.1))
    writeAtomic (dir / "used") (String.join ((used.toList.filter fun (k, _) => keys'.contains k).map
      fun (k, t) => s!"{k} {t}\n")).toUTF8
    for h in drop do
      try IO.FS.removeFile (Cas.blobPath dir h) catch _ => pure ()
  lockH.unlock
  let t1 ← IO.monoMsNow
  say s!"build-cache gc{if dry then " (dry run)" else ""}: {idx.length} records -> {idx'.length}; blobs {named.length} -> {named.length - drop.length}; {mb before} -> {mb kept} (budget {mb budget}){if kept > budget then "; over budget: everything kept is pinned (used in the last " ++ toString pinHours ++ " h)" else ""}; {mb freed} of blobs deleted (space returns once no workspace clones them) ({t1 - t0} ms)\n"
  return 0

def usage : String :=
  "usage: mochi build-cache get [--dir D | --url U] | build-cache put [--dir D] [--no-build] | build-cache gc --budget SIZE[K|M|G] [--dir D] [--pin-hours H] [--dry-run]   (in a Lake package for get/put; without --dir, the machine's cache)\n"

/-- `gc`'s options: budget, directory, pin hours, dry run. -/
def gcArgs : List String → Option Nat → Option FilePath → Nat → Bool → Option (Option Nat × Option FilePath × Nat × Bool)
  | [], b, d, h, dry => some (b, d, h, dry)
  | "--budget" :: v :: rest, _, d, h, dry => (parseBytes v).bind fun b => gcArgs rest (some b) d h dry
  | "--dir" :: v :: rest, b, _, h, dry => gcArgs rest b (some v) h dry
  | "--pin-hours" :: v :: rest, b, d, _, dry => v.toNat?.bind fun h => gcArgs rest b d h dry
  | "--dry-run" :: rest, b, d, h, _ => gcArgs rest b d h true
  | _, _, _, _, _ => none

def main : List String → IO UInt32
  | ["get"] => get (.url defaultUrl)
  | ["get", "--url", u] => get (.url u)
  | ["get", "--dir", d] => get (.dir d)
  | ["put", "--dir", d] => put d true
  | ["put", "--dir", d, "--no-build"] => put d false
  | ["put"] => do put (← Cas.cacheDir) true
  | ["put", "--no-build"] => do put (← Cas.cacheDir) false
  | "gc" :: rest => do
    match gcArgs rest none none 24 false with
    | some (some b, d, h, dry) => gcCmd (d.getD (← Cas.cacheDir)) b h dry
    | _ => warn usage; return 2
  | _ => do warn usage; return 2

end Mochi.Shell.BuildCache
