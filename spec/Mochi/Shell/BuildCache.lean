import Mochi.BuildCache.Core
import Mochi.Shell.Cas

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

/-- The workspace: SHA-256 of each `.lean` source and env file, and `@platform`. -/
def workspace (root : FilePath) : IO (Std.HashMap String String × List (String × String) × List (String × String)) := do
  let ps := (← walkRel root "").filter (·.endsWith ".lean")
  let srcs := ps.zip (← hashFiles (ps.map fun (p : String) => root / p))
  let mut env := #[]
  for f in envFiles do
    if ← (root / f).pathExists then env := env.push (f, ← hashFile (root / f))
  let m : Std.HashMap String String := Std.HashMap.ofList (srcs.toList ++ env.toList ++ [("@platform", System.Platform.target)])
  return (m, srcs.toList, env.toList)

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
  let r ← IO.Process.output { cmd := "curl", args := #["-sfL", "--compressed", "-o", out.toString, url] }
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
  -- `getPlan ws text = (plan ws idx).2`: the files `get_sound` is about
  let (good, pl) := plan (fun p => m[p]?) idx
  let build := root / ".lake" / "build"
  let mut have_ := #[]
  for (p, h) in pl do
    if ← (build / p).pathExists then have_ := have_.push (p, h)
  let hs ← hashFiles (have_.map fun (p, _) => build / p)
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
    if ← (try Cas.placeBlob f (build / p) (Cas.linkSafe p) catch _ => pure false) then return true
    writeAtomic (build / p) b; return true)
  let mut wrote := 0
  let mut bad := 0
  for t in places do
    if (← IO.ofExcept (← IO.wait t)) then wrote := wrote + 1 else bad := bad + 1
  let t1 ← IO.monoMsNow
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
  let us := units srcs env System.Platform.target (fun p => importsOf (srcText.getD p "")) outs.toList
  IO.FS.createDirAll dir
  let lockH ← IO.FS.Handle.mk (dir / "lock") .append
  lockH.lock
  let old := decodeIndex (← fetchIndex (.dir dir))
  let new := putAppend old us
  let mut blobs := 0
  let mut bytes := 0
  for (_, e) in new do
    for (p, h) in e.outs do
      let f := dir / blobRel h
      unless ← f.pathExists do
        -- a clone of the output (no copy), checked against the hash recorded
        let src := root / ".lake" / "build" / p
        if !(← Cas.putFile dir src h) then lockH.unlock; warn s!"error: {p} changed during put\n"; return 1
        blobs := blobs + 1; bytes := bytes + (← src.metadata).byteSize.toNat
  let h ← IO.FS.Handle.mk (dir / "index") .append
  h.putStr (String.join (new.map fun (k, e) => encodeEntry k e))
  h.flush
  lockH.unlock
  let t1 ← IO.monoMsNow
  say s!"build-cache put: {us.length} build steps, {new.length} new records, {blobs} new blobs ({bytes / 1000000} MB) ({t1 - t0} ms)\n"
  return 0

def usage : String :=
  "usage: mochi build-cache get [--dir D | --url U] | build-cache put [--dir D] [--no-build]   (in a Lake package; without --dir, put adds to this machine's cache)\n"

def main : List String → IO UInt32
  | ["get"] => get (.url defaultUrl)
  | ["get", "--url", u] => get (.url u)
  | ["get", "--dir", d] => get (.dir d)
  | ["put", "--dir", d] => put d true
  | ["put", "--dir", d, "--no-build"] => put d false
  | ["put"] => do put (← Cas.cacheDir) true
  | ["put", "--no-build"] => do put (← Cas.cacheDir) false
  | _ => do warn usage; return 2

end Mochi.Shell.BuildCache
