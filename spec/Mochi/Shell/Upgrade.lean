import Mochi.Remote.Upgrade
import Mochi.Shell.BuildCache

/-!
# `mochi upgrade`: the shell (trusted; `docs/TCB.md`)

Fetches what a deploy published (`Mochi.Remote.Upgrade`) with `curl`, checks the
candidate with `Remote.accept` (published hash, and its own `mochi version`
says the remote's protocol) and puts it over this client with one rename. With
no published binary for this platform (or `--from-source`) it fetches the
published source, checks the tarball's hash, and builds `mochi` with `lake`.
-/

namespace Mochi.Shell.Upgrade

open System Mochi.Remote
open Mochi.Shell.BuildCache (say warn curlTo)

/-- The canonical store's server, when neither `--remote`, a clone's remote nor `MOCHI_REMOTE` says. -/
def defaultUrl : String := "https://mochi.kirancodes.me"

structure Opts where
  url : String
  fromSource : Bool := false
  output : Option FilePath := none
  force : Bool := false
  background : Bool := false

def usage : String :=
  "usage: mochi upgrade [--remote URL] [--from-source] [--output FILE] [--force]\n" ++
  "  install the mochi client matching URL's protocol (URL/dl/), over this one unless --output\n"

def parseOpts (dflt : String) : List String → Opts → Option Opts
  | [], o => some o
  | "--remote" :: u :: r, o => parseOpts dflt r { o with url := u }
  | "--from-source" :: r, o => parseOpts dflt r { o with fromSource := true }
  | "--output" :: f :: r, o => parseOpts dflt r { o with output := some f }
  | "--force" :: r, o => parseOpts dflt r { o with force := true }
  | _, _ => none

def fetchText (url : String) : IO (Option String) := do
  let r ← IO.Process.output { cmd := "curl", args := #["-q", "-sfL", "--max-time", "15", "--max-filesize", "4096", url] }
  return if r.exitCode == 0 then some r.stdout else none

def exeRights : IO.AccessRight → IO.FileRight := fun x =>
  { user := { read := true, write := true, execution := true }, group := x, other := x }

/-- What `exe version ARGS` prints ("" if it does not run). -/
def versionOf (exe : FilePath) (args : Array String := #[]) : IO String := do
  try
    IO.setAccessRights exe (exeRights { read := true, execution := true })
    return (← IO.Process.output { cmd := exe.toString, args := #["version"] ++ args }).stdout
  catch _ => return ""

/-- Probe a candidate without discarding a failed process's status or stderr. -/
def checkedVersionOf (exe : FilePath) (args : Array String := #[]) : IO (Except String String) := do
  try
    IO.setAccessRights exe (exeRights { read := true, execution := true })
    let r ← IO.Process.output { cmd := exe.toString, args := #["version"] ++ args }
    if r.exitCode != 0 then
      return .error s!"version {" ".intercalate args.toList} exited {r.exitCode}: {(r.stderr ++ r.stdout).trimAscii}"
    return .ok r.stdout
  catch e => return .error s!"cannot execute the downloaded client: {e}"

def run (cmd : String) (args : Array String) (cwd : Option FilePath := none) : IO (Except String Unit) := do
  let r ← IO.Process.output { cmd, args, cwd }
  return if r.exitCode == 0 then .ok () else .error s!"{cmd} {" ".intercalate args.toList} failed: {(r.stderr ++ r.stdout).trimAscii}"

/-- Build `mochi` from the published source of protocol `want` in `dir`: the
built binary and its hash (the tarball's hash was checked against the published one). -/
def fromSource (url : String) (want : Nat) (dir : FilePath) : IO (Except String (FilePath × String)) := do
  let tgz := dir / "src.tar.gz"
  unless ← curlTo (srcUrl url want) tgz do return .error s!"cannot fetch {srcUrl url want}"
  let some sha ← fetchText (srcUrl url want ++ ".sha256") | return .error s!"cannot fetch {srcUrl url want}.sha256"
  let h := Mochi.BuildCache.sha256Hex (← IO.FS.readBinFile tgz)
  unless publishedHash sha == h do return .error s!"{srcUrl url want} does not match its published hash"
  let src := dir / "src"
  IO.FS.createDirAll src
  if let .error e ← run "tar" #["xzf", tgz.toString, "-C", src.toString] then return .error e
  let spec := src / "spec"
  if let some seed ← IO.getEnv "MOCHI_LAKE_SEED" then
    -- a build cache to start from (a spec/.lake of a nearby checkout)
    let _ ← run "cp" ((if System.Platform.isOSX then #["-c"] else #[]) ++ #["-R", seed, (spec / ".lake").toString])
  warn s!"building mochi (protocol {want}) from source with lake; this takes a minute or two\n"
  -- Bootstrap from the shared cache through Mochi, rather than copying another
  -- workspace. A missing cache is optional; the ordinary native build still works.
  if (← IO.getEnv "MOCHI_LAKE_SEED").isNone then
    let cacheUrl := (if url.endsWith "/" then (url.dropEnd 1).toString else url) ++ "/build-cache"
    let _ ← run (← IO.appPath).toString #["build-cache", "get", "--url", cacheUrl] spec
  let built ← IO.Process.output { cmd := "nice", args := #["lake", "build", "mochi"], cwd := some spec, env := #[("LEAN_NUM_THREADS", some "6")] }
  if built.exitCode != 0 then return .error s!"native build failed: {(built.stderr ++ built.stdout).trimAscii}"
  let bin := spec / ".lake" / "build" / "bin" / "mochi"
  return .ok (bin, Mochi.BuildCache.sha256Hex (← IO.FS.readBinFile bin))

/-- Put `src` at `dest`: a copy beside `dest`, then one rename, so `dest` is
the old client or the new one, never half of one. -/
def install (src dest : FilePath) : IO Unit := do
  let tmp : FilePath := dest.toString ++ s!".upgrade{← IO.Process.getPID}"
  IO.FS.writeBinFile tmp (← IO.FS.readBinFile src)
  IO.setAccessRights tmp (exeRights { read := true, execution := true })
  IO.FS.rename tmp dest

/-- `mochi upgrade`: the installed path, or an error to print. -/
def upgrade (o : Opts) : IO (Except String FilePath) := do
  let some vt ← fetchText (versionUrl o.url) |
    return .error s!"{o.url} publishes no mochi clients ({versionUrl o.url} not found): ask the lead to deploy it with tools/site/mochid/deploy-from-mochi.sh"
  let some want := parseVersion vt | return .error s!"{versionUrl o.url} is not a protocol version"
  let dest ← match o.output with
    | some f => pure f
    | none => do IO.FS.realPath (← IO.appPath)
  -- the build the remote's clients were made from (absent before builds were published)
  let build := (← fetchText (headUrl o.url want)).bind parseBuild
  if o.background then
    unless o.url == defaultUrl && want == version.toNat && build.any (· > buildChange) do
      return .ok dest
  let buildText := match build with | some b => s!", build {b}" | none => ""
  unless needsFetch version.toNat buildChange want build (o.force || o.output.isSome) do
    say s!"mochi is up to date: protocol {want}{buildText}, as {o.url} ({dest}, build {buildChange})\n"
    return .ok dest
  let dir ← IO.FS.createTempDir
  try
    let plat := platformOf System.Platform.target
    let mut cand : Option (FilePath × String) := none
    if !o.fromSource then
      if let some p := plat then
        let bin := dir / "mochi"
        if ← curlTo (binUrl o.url want p) bin then
          if let some sha ← fetchText (binUrl o.url want p ++ ".sha256") then
            cand := some (bin, sha)
        if cand.isNone then
          warn s!"{o.url} publishes no mochi-{p} for protocol {want}; building it from the published source\n"
      else warn s!"{o.url} publishes no clients for {System.Platform.target}; building from the published source\n"
    if cand.isNone then
      match ← fromSource o.url want dir with
      | .ok (b, h) => cand := some (b, h)
      | .error e => return .error e
    let some initial := cand | return .error "no client to install"
    let mut bin := initial.1
    let mut sha := initial.2
    let mut h := Mochi.BuildCache.sha256Hex (← IO.FS.readBinFile bin)
    unless publishedHash sha == h do
      return .error s!"the new client failed its check: SHA-256 mismatch (downloaded {h}, published {publishedHash sha}); {dest} is unchanged"
    let mut probe ← checkedVersionOf bin
    if let .error e := probe then
      if o.fromSource || initial.1 != dir / "mochi" then
        return .error s!"the native client cannot run: {e}; {dest} is unchanged"
      warn s!"the published client cannot run on this system: {e}\nbuilding the hash-checked published source instead\n"
      match ← fromSource o.url want dir with
      | .error why => return .error s!"{e}; source fallback failed: {why}; {dest} is unchanged"
      | .ok (native, nativeSha) =>
        bin := native; sha := nativeSha; h := nativeSha
        probe ← checkedVersionOf bin
    let .ok out := probe | do
      let reason := match probe with | .error e => e | .ok _ => "no version output"
      return .error s!"the native client cannot run: {reason}; {dest} is unchanged"
    let buildProbe ← checkedVersionOf bin #["--build"]
    if build.isSome then
      if let .error e := buildProbe then
        return .error s!"the new client cannot report its build: {e}; {dest} is unchanged"
    let outBuild := buildProbe.toOption.getD ""
    unless acceptBuild want build sha h out outBuild do
      return .error s!"the new client failed its check: protocol/build mismatch (reported {repr out.trimAscii.toString}, build {repr outBuild.trimAscii.toString}; wanted protocol {want}{buildText}); {dest} is unchanged"
    if o.background then
      let running ← IO.Process.output { cmd := dest.toString, args := #["version", "--build"] }
      unless running.exitCode == 0 && parseBuild running.stdout == some buildChange do
        return .error "client changed during background update"
    try install bin dest
    catch e => return .error s!"cannot replace {dest} ({e}); try: mochi upgrade --output FILE"
    say s!"upgraded mochi to protocol {want}{buildText}: {dest}\n"
    return .ok dest
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end Mochi.Shell.Upgrade
