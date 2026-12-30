import Mochi.Remote.Upgrade
import Mochi.Shell.Retry
import Mochi.Shell.BuildCache

/-!
# `mochi upgrade`: the shell (trusted; `docs/TCB.md`)

Fetches what a deploy published (`Mochi.Remote.Upgrade`) with `curl`, checks the
candidate with `Remote.acceptBuild` (published hash, protocol and build)
and publishes under a lock with one rename. Explicit upgrades without a
platform binary (or with `--from-source`) can also fetch the
published source, checks the tarball's hash, and builds `mochi` with `lake`.
-/

namespace Mochi.Shell.Upgrade

open System Mochi.Remote
open Mochi.Shell.BuildCache (say warn)

/-- The canonical store's server, when neither `--remote`, a clone's remote nor `MOCHI_REMOTE` says. -/
def defaultUrl : String := "https://mochi.kirancodes.me"

structure Opts where
  url : String
  fromSource : Bool := false
  output : Option FilePath := none
  force : Bool := false
  automatic : Bool := false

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

/-- Automatic requests are made only by the clean worker. No curlrc, proxy
from the caller, redirects, or repository URL participates in that decision. -/
private def fetch (automatic : Bool) (url : String) (output : Option FilePath := none) :
    IO (Except String String) := do
  let policy := if automatic then #["--proto", "=https"] else #["-L"]
  let opts := match output with
    | none => #["--max-time", if automatic then "3" else "15", "--max-filesize", "4096"]
    | some path => #["--max-time", "300", "--max-filesize", "536870912", "-o", path.toString]
  let result ← IO.Process.output {
    cmd := "curl", args := #["-q", "-fsS"] ++ policy ++ opts ++ #["--", url] }
  if result.exitCode != 0 then return .error s!"cannot fetch {url} ({result.stderr.trimAscii})"
  return .ok result.stdout

private def release (o : Opts) : IO (Except String (Nat × Option Nat)) := do
  -- This pointer is renamed last, after the payloads and hashes.
  if let .ok s ← fetch o.automatic (dlBase o.url ++ "/current") then
    let [v, b] := s.trimAscii.toString.splitOn " " | return .error "invalid release pointer"
    let some want := parseVersion v | return .error "invalid published protocol"
    let some build := parseBuild b | return .error "invalid published build"
    return .ok (want, some build)
  -- Only explicit upgrades may target a legacy server without the pointer.
  if o.automatic then return .error "release unavailable"
  let .ok vt ← fetch false (versionUrl o.url) | return .error s!"cannot fetch {versionUrl o.url}"
  let some want := parseVersion vt | return .error s!"{versionUrl o.url} is not a protocol version"
  let build := (← fetch false (headUrl o.url want)).toOption.bind parseBuild
  return .ok (want, build)


def exeRights : IO.AccessRight → IO.FileRight := fun x =>
  { user := { read := true, write := true, execution := true }, group := x, other := x }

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
def fromSource (o : Opts) (want : Nat) (dir : FilePath) : IO (Except String (FilePath × String)) := do
  let url := o.url
  let tgz := dir / "src.tar.gz"
  if let .error e ← fetch o.automatic (srcUrl url want) (some tgz) then return .error e
  let .ok sha ← fetch o.automatic (srcUrl url want ++ ".sha256") | return .error s!"cannot fetch {srcUrl url want}.sha256"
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

/-- Compare against the build at the installed path while holding the install lock. -/
def canPublish (installed offered : Nat) (verified : Bool) : Bool :=
  verified && decide (installed < offered)

/-- Staging and the destination share a filesystem. The file probed here is
the file renamed. Only publication takes the lock, never the network or Lake. -/
private def publish (o : Opts) (dest bin : FilePath) (want : Nat) (build : Option Nat)
    (verified : Bool) : IO (Except String FilePath) := do
  if !verified then return .error "client verification failed"
  let some lock ← lockFile (dest.toString ++ ".update-lock") true |
    return .error "cannot lock the client installation"
  try
    -- An explicit export must never cause us to execute an arbitrary
    -- existing output file. An alias for this client is still an upgrade.
    let replacing ← if o.output.isNone then pure true
      else if ← dest.pathExists then do
        pure ((← IO.FS.realPath dest) == (← IO.FS.realPath (← IO.appPath)))
      else pure false
    if replacing then
      let installed ← IO.Process.output { cmd := dest.toString, args := #["version", "--build"] }
      let some live := parseBuild installed.stdout | return .error "cannot read installed build"
      if installed.exitCode != 0 then return .error "cannot probe installed build"
      if let some b := build then
        if !canPublish live b verified then
          -- An explicit rebuild can replace itself, never a newer concurrent winner.
          unless !o.automatic && o.force && live == b && live == buildChange do
            return .ok dest
      else if o.automatic || live != buildChange then
        return .error "cannot replace a changed client without a published build"
    IO.FS.rename bin dest
  finally
    lock.unlock
  unless o.automatic do say s!"upgraded mochi to protocol {want}, build {build.getD 0}: {dest}\n"
  return .ok dest

/-- Private directory under the destination parent, even if TMPDIR is on
another filesystem or mounted noexec. mktemp creates it mode 0700. -/
private def staging (dest : FilePath) : IO FilePath := do
  let r ← IO.Process.output { cmd := "mktemp", args := #["-d", dest.toString ++ ".install.XXXXXXXX"] }
  if r.exitCode != 0 then throw (IO.userError s!"cannot stage beside {dest}")
  return System.FilePath.mk (r.stdout.dropSuffix "\n").toString

/-- Download the checked platform binary. An interrupted transfer is a
failure, not a request to start a source build. -/
private def download (o : Opts) (want : Nat) (dir : FilePath) :
    IO (Except String (FilePath × String)) := do
  let bin := dir / "mochi"
  if !o.fromSource then
    if let some p := platformOf System.Platform.target then
      let nix ← (System.FilePath.mk "/run/current-system").pathExists
      let platforms := if nix && p.startsWith "linux-" then [p ++ "-nix", p] else [p]
      for platform in platforms do
        let url := binUrl o.url want platform
        if let .ok sha ← fetch o.automatic (url ++ ".sha256") then
          if let .error e ← fetch o.automatic url (some bin) then return .error e
          return .ok (bin, sha)
      unless o.automatic do
        warn s!"{o.url} publishes no mochi-{p} for protocol {want}; building it from the published source\n"
  if o.automatic then return .error "platform client unavailable"
  fromSource o want dir

/-- All callers share the download, acceptance and atomic publication path. -/
def upgrade (o : Opts) : IO (Except String FilePath) := do
  if o.automatic && o.url != defaultUrl then return .error "invalid release origin"
  let .ok (want, build) ← release o | return .error s!"cannot read the published version at {o.url}"
  let dest ← match o.output with
    | some f => pure f
    | none => IO.FS.realPath (← IO.appPath)
  if o.automatic then
    unless version.toNat ≤ want && build.any (· > buildChange) do return .ok dest
  unless needsFetch version.toNat buildChange want build (o.force || o.output.isSome) do
    say s!"mochi is up to date: protocol {want}, build {buildChange} ({dest})\n"
    return .ok dest
  let dir ← try staging dest catch e => return .error e.toString
  try
    let candidate ← download o want dir
    let .ok initial := candidate | return candidate.map Prod.fst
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
      match ← fromSource o want dir with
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
    let verified := acceptBuild want build sha h out outBuild
    unless verified do
      return .error s!"the new client failed its check: protocol/build mismatch (reported {repr out.trimAscii.toString}, build {repr outBuild.trimAscii.toString}; wanted protocol {want}, build {build}); {dest} is unchanged"
    publish o dest bin want build verified
  catch e => return .error e.toString
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end Mochi.Shell.Upgrade
