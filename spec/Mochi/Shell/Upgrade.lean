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
    | none => #["--max-time", if automatic then "6" else "15", "--max-filesize", "4096"]
    | some path => #["--max-time", if automatic then "48" else "300", "--max-filesize", "536870912", "-o", path.toString]
  let result ← IO.Process.output {
    cmd := "curl", args := #["-q", "-fsS"] ++ policy ++ opts ++ #["--", url] }
  if result.exitCode != 0 then return .error s!"cannot fetch {url} (curl {result.exitCode}: {result.stderr.trimAscii})"
  return .ok result.stdout

private def release (o : Opts) : IO (Except String (Nat × Option Nat × Bool)) := do
  -- This pointer is renamed last, after the payloads and hashes.
  let pointer ← fetch o.automatic (dlBase o.url ++ "/current")
  if let .ok s := pointer then
    let [v, b] := s.trimAscii.toString.splitOn " " | return .error "invalid release pointer"
    let some want := parseVersion v | return .error "invalid published protocol"
    let some build := parseBuild b | return .error "invalid published build"
    return .ok (want, some build, false)
  -- Only explicit upgrades may target a legacy server without the pointer.
  if o.automatic then
    let .error reason := pointer | return .error "invalid release pointer"
    return .error reason
  let .ok vt ← fetch false (versionUrl o.url) | return .error s!"cannot fetch {versionUrl o.url}"
  let some want := parseVersion vt | return .error s!"{versionUrl o.url} is not a protocol version"
  let build := (← fetch false (headUrl o.url want)).toOption.bind parseBuild
  return .ok (want, build, true)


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

/-- A dispatch needs a known protocol floor and time left on the caller's clock. -/
def mayDispatch (required : Option Nat) (available elapsed budget : Nat) : Bool :=
  decide (elapsed < budget) && required.any (· ≤ available)

@[extern "mochi_managed_client"] opaque managedClient : BaseIO UInt8
@[extern "mochi_release_budget_ms"] private opaque budgetMs : BaseIO UInt32

/-- A probe is also required on a failed install. Only a known compatible
client may continue, and only within this invocation's deadline. -/
private def authorize (dest : FilePath) (required : Nat) (start : Nat) :
    IO (Except String FilePath) := do
  let r ← IO.Process.output {cmd := dest.toString, args := #["version"]}
  let some v := parseVersion (r.stdout.dropPrefix "mochi protocol ").toString
    | return .error "cannot read installed protocol"
  unless r.exitCode == 0 && r.stdout == s!"mochi protocol {v}\n" do
    return .error "invalid installed protocol"
  unless mayDispatch (some required) v ((← IO.monoMsNow) - start) (← budgetMs).toNat do
    return .error s!"cannot dispatch protocol {v} (server requires {required}, deadline {(← budgetMs)} ms)"
  return .ok dest

/-- M1 consists of 16 KiB pages, each preceded by a little-endian basis
offset. The final page can be shorter. All ones means a zero basis. -/
def reconstruct (basis data : ByteArray) : Option ByteArray := do
  let mut out := ByteArray.emptyWithCapacity data.size
  let page := 16384
  for block in [:((data.size + page + 3) / (page + 4))] do
    let i := block * (page + 4)
    if i + 4 ≥ data.size then failure
    let offset := data[i]!.toNat + 256 * data[i+1]!.toNat +
      65536 * data[i+2]!.toNat + 16777216 * data[i+3]!.toNat
    let n := min page (data.size - i - 4)
    if offset == 0xffffffff then
      out := data.copySlice (i+4) out out.size n false
    else
      if offset + n > basis.size then failure
      for j in [:n] do
        out := out.push (basis[offset+j]! + data[i+4+j]!)
  return out

private def digest (path : FilePath) : IO String := do
  let r ← IO.Process.output (if System.Platform.isOSX then
    {cmd := "shasum", args := #["-a", "256", "--", path.toString]}
    else {cmd := "sha256sum", args := #["--", path.toString]})
  if r.exitCode != 0 then throw <| IO.userError s!"hashing {path}: {r.stderr.trimAscii}"
  return publishedHash r.stdout

private def isDigest (s : String) : Bool :=
  s.length == 64 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

/-- The index authenticates both the compressed pack and the reconstructed
executable. A nonmatching basis selects the self-contained pack up front. -/
private def unpack (o : Opts) (want : Nat) (platform : String) (dir dest cache : FilePath)
    (index : String) : IO (Except String (FilePath × String)) := do
  let [target, full, prior, delta] := index.trimAscii.toString.splitOn " "
    | return .error "invalid M1 client index"
  unless isDigest target && isDigest full && ((prior == "-" && delta == "-") ||
      (isDigest prior && isDigest delta)) do return .error "invalid client digest"
  let bin := dir / "mochi"
  if ← cache.pathExists then
    if (← digest cache) == target then
      IO.FS.writeBinFile bin (← IO.FS.readBinFile cache)
      return .ok (bin, target)
  let mut basis := ByteArray.empty
  let mut id := full
  if prior != "-" then
    let regular ← try pure ((← dest.metadata).type == .file) catch _ => pure false
    if regular then
      if (← digest dest) == prior then
        basis ← IO.FS.readBinFile dest
        id := delta
  let url := s!"{dlBase o.url}/v{want}/packs/mochi-{platform}/{id}.gz"
  let archive := dir / "pages.gz"
  if let .error e ← fetch o.automatic url (some archive) then return .error e
  if (← digest archive) != id then return .error s!"compressed SHA-256 mismatch: {url}"
  let data := dir / "pages"
  if let .error e ← run "gzip" #["-dn", archive.toString] then return .error e
  let some bytes := reconstruct basis (← IO.FS.readBinFile data)
    | return .error "invalid M1 page or basis"
  IO.FS.writeBinFile bin bytes
  return .ok (bin, target)

/-- Private directory under the destination parent, even if TMPDIR is on
another filesystem or mounted noexec. mktemp creates it mode 0700. -/
private def staging (dest : FilePath) : IO FilePath := do
  let r ← IO.Process.output { cmd := "mktemp", args := #["-d", dest.toString ++ ".install.XXXXXXXX"] }
  if r.exitCode != 0 then throw (IO.userError s!"cannot stage beside {dest}")
  return System.FilePath.mk (r.stdout.dropSuffix "\n").toString

/-- Fetch once under the same per-user lock for both installed paths.
An interrupted transfer is never retried as a different artifact. -/
private def download (o : Opts) (want : Nat) (dir dest cache : FilePath) (legacy : Bool) :
    IO (Except String (FilePath × String)) := do
  let bin := dir / "mochi"
  if !o.fromSource then
    if let some p := platformOf System.Platform.target then
      let nix ← (System.FilePath.mk "/run/current-system").pathExists
      let platform := if nix && p.startsWith "linux-" then p ++ "-nix" else p
      if !legacy then
        match ← fetch o.automatic (binUrl o.url want platform ++ ".m1") with
        | .error e => return .error e
        | .ok index => return ← unpack o want platform dir dest cache index
      -- Explicit upgrades against servers predating /current.
      for name in (if platform == p then [p] else [platform, p]) do
        let url := binUrl o.url want name
        if let .ok sha ← fetch false (url ++ ".sha256") then
          if let .error e ← fetch false url (some bin) then return .error e
          return .ok (bin, sha)
      warn s!"{o.url} publishes no mochi-{p} for protocol {want}; building it from the published source\n"
  if o.automatic then return .error "platform client unavailable"
  fromSource o want dir

private def installLocked (o : Opts) (want : Nat) (build : Option Nat)
    (dest cache : FilePath) (legacy : Bool) : IO (Except String FilePath) := do
  -- Recheck before taking any bytes off the network. Do not execute an
  -- arbitrary --output file, even if it exists.
  let replacing ← if o.output.isNone then pure true
    else if ← dest.pathExists then do
      pure ((← IO.FS.realPath dest) == (← IO.FS.realPath (← IO.appPath)))
    else pure false
  let mut live := buildChange
  if replacing then
    let installed ← IO.Process.output { cmd := dest.toString, args := #["version", "--build"] }
    let some b := parseBuild installed.stdout | return .error "cannot read installed build"
    if installed.exitCode != 0 then return .error "cannot probe installed build"
    live := b
    if let some offered := build then
      unless b < offered || (!o.automatic && o.force && b == offered && b == buildChange) do
        return .ok dest
    else if o.automatic || live != buildChange then
      return .error "cannot replace a changed client without a published build"
  let dir ← staging dest
  try
    let candidate ← download o want dir dest cache legacy
    let .ok initial := candidate | return candidate.map Prod.fst
    let mut bin := initial.1
    let mut sha := initial.2
    let mut h ← digest bin
    unless publishedHash sha == h do
      return .error s!"the new client failed its check: SHA-256 mismatch (downloaded {h}, published {publishedHash sha}); {dest} is unchanged"
    let mut probe ← checkedVersionOf bin
    if let .error e := probe then
      if !legacy || o.fromSource || initial.1 != dir / "mochi" then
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
    if o.automatic then
      unless canPublish live (build.getD 0) verified do return .error "refused non-advancing publication"
      -- One replaceable cache entry per user. Cache hits still pass every check.
      let tmp ← staging cache
      try
        IO.FS.writeBinFile (tmp / "client") (← IO.FS.readBinFile bin)
        IO.FS.rename (tmp / "client") cache
      finally
        IO.FS.removeDirAll tmp
    IO.FS.rename bin dest
    unless o.automatic do say s!"upgraded mochi to protocol {want}, build {build.getD 0}: {dest}\n"
    return .ok dest
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def install (o : Opts) (want : Nat) (build : Option Nat) (dest : FilePath)
    (legacy : Bool) : IO (Except String FilePath) := do
  try
    let home := System.FilePath.mk ((← IO.getEnv "HOME").getD ".")
    let root := home / ".cache" / "mochi" / "updates"
    IO.FS.createDirAll root
    let some lock ← lockFile (root / "lock") true | return .error "cannot lock client updates"
    try
      return ← installLocked o want build dest (root / "client") legacy
    finally
      lock.unlock
  catch e => return .error e.toString

/-- The caller has a separate monotonic watchdog even if the worker is
blocked in curl, flock, a probe or filesystem I/O. -/
def upgrade (o : Opts) : IO (Except String FilePath) := do
  let start ← IO.monoMsNow
  if o.automatic && o.url != defaultUrl then return .error "invalid release origin"
  let info ← release o
  let .ok (want, build, legacy) := info | do
    let .error reason := info | return .error "invalid release"
    return .error reason
  -- After a concurrent rename, /proc/self/exe may name a deleted inode.
  -- The launcher identified the stable slot before starting the worker.
  let dest ← if o.automatic then do
      let some home ← IO.getEnv "HOME" | return .error "no installation home"
      let slot ← managedClient
      if slot == 0 then return .error "not a managed client"
      pure (System.FilePath.mk home / (if slot == 1 then ".local" else "mochi-host") / "bin" / "mochi")
    else match o.output with
      | some f => pure f
      | none => IO.FS.realPath (← IO.appPath)
  if o.automatic && want < version.toNat then return ← authorize dest want start
  unless needsFetch version.toNat buildChange want build (o.force || o.output.isSome) do
    if o.automatic then return ← authorize dest want start
    say s!"mochi is up to date: protocol {want}, build {buildChange} ({dest})\n"
    return .ok dest
  let result ← install o want build dest legacy
  unless o.automatic do return result
  if let .error reason := result then IO.eprintln s!"mochi: client update failed: {reason}"
  authorize dest want start

end Mochi.Shell.Upgrade
