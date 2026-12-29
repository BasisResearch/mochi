import Mochi.Disk.MirrorH
import Mochi.Disk.RTab2Run
import Mochi.Disk.IxWrite
import Mochi.Disk.DepsTab
import Mochi.Disk.Reads
import Mochi.Shell.RemoteGet

/-!
# C27-T-D1: `mochi mirror DIR --remote URL` (shell)

Keeps `DIR/objects` and `DIR/log` as a copy of the server's store files, each
with its hash state (`DIR/<file>.hstate`: chunks hashed, chain value), synced by
`GET /api/mirror` and accepted only by `syncTakeH` (`syncTakeH_some`,
`syncH_ok`). A refused reply (a damaged copy or reply, or a copy that is not a
prefix any more) is followed by a whole fetch, checked the same way. Then the
index tables (`DIR/tabs`, M7's writer) are rebuilt when the copy changed.
`--verify` rehashes the whole copy and compares it with the server's file hash.
Unverified shell, like `IxWrite.lean` (`docs/TCB.md`).
-/

namespace Mochi.Disk

open Mochi.Impl

/-- `curl` GET of a URL's bytes, with the project's token (`RemoteGet.spawnGet`). -/
def mirrorGet (url : String) : IO (Except String ByteArray) := do
  try
    let child ← Mochi.Shell.RemoteGet.spawnGet #["-sS", "--fail-with-body"] url
    let errTask ← IO.asTask child.stderr.readToEnd
    let out ← child.stdout.readBinToEnd
    let err ← IO.ofExcept errTask.get
    if (← child.wait) = 0 then return .ok out
    return .error s!"{err.trimAscii} {((String.fromUTF8? out).getD "").trimAscii}"
  catch e => return .error s!"{e}"

def encHState (h : HState) : ByteArray := (u64s h.k).toByteArray ++ h.c

def decHState (b : ByteArray) : Option HState :=
  if b.size == 40 then some ⟨rdU64 b 0, b.extract 8 40⟩ else none

/-- The bytes `[a, size)` of a file (empty if it is missing or shorter), copied
out of a mapping: only those bytes are read. -/
def readFrom (path : String) (a : Nat) : IO ByteArray := do
  if !(← System.FilePath.pathExists path) then return .empty
  if (← System.FilePath.metadata path).byteSize == 0 then return .empty
  let m ← Mmap.open path
  return m.slice a (m.size - a)

def fileSize (path : String) : IO Nat := do
  if !(← System.FilePath.pathExists path) then return 0
  return (← System.FilePath.metadata path).byteSize.toNat

/-- Sync one file; `some true` if it grew, `some false` if unchanged, `none` on failure. -/
def syncFile (url dir f : String) : IO (Option Bool) := do
  let path := s!"{dir}/{f}"
  let hp := s!"{dir}/{f}.hstate"
  let z : HState := ⟨0, zero32⟩
  let n ← fileSize path
  let hb ← readFrom hp 0
  let h := if n == 0 then z else (decHState hb).getD z
  let h := if CH * h.k ≤ n then h else z
  let tl ← do
    let b ← readFrom path (n - tailN)
    pure (b.extract 0 (n - (n - tailN)))
  let own ← readFrom path (CH * h.k)
  let ask (from_ : Nat) : IO (Except String ByteArray) := mirrorGet s!"{url}/api/mirror?file={f}&from={from_}"
  match ← ask n with
  | .error e => IO.eprintln s!"mirror: {f}: {e}"; return none
  | .ok rep =>
    match syncTakeH n tl h own rep with
    | some (s, h') =>
      if s.size == 0 then return some false
      if (← writePath path s 3) != 0 then IO.eprintln s!"mirror: {f}: append failed"; return none
      if !(← fsyncPath path) then IO.eprintln s!"mirror: {f}: fsync failed"; return none
      if !(← replaceTable hp (encHState h')) then return none
      return some true
    | none =>
      IO.eprintln s!"mirror: {f}: the reply did not match the copy (damaged, or not a prefix any more); fetching it whole"
      match ← ask 0 with
      | .error e => IO.eprintln s!"mirror: {f}: {e}"; return none
      | .ok rep0 =>
        match syncTakeH 0 .empty z .empty rep0 with
        | none => IO.eprintln s!"mirror: {f}: the whole file's reply did not check either; nothing changed"; return none
        | some (s, h') =>
          if !(← replaceTable path s) then return none
          if !(← replaceTable hp (encHState h')) then return none
          return some true

/-- Rehash the whole copy and compare with the server's file hash. -/
def verifyFile (url dir f : String) : IO Bool := do
  let b ← readFrom s!"{dir}/{f}" 0
  match ← mirrorGet s!"{url}/api/mirror?file={f}&from={b.size}" with
  | .error e => IO.eprintln s!"mirror: {f}: {e}"; return false
  | .ok rep =>
    let t := b.size - (b.size - tailN)
    let ok := rdU64 rep 0 == b.size && rep.size ≥ 16 + t + 64 &&
      (resume ⟨0, zero32⟩ b).1.toList == (rep.extract (16 + t + 32) (16 + t + 64)).toList
    IO.println s!"mirror: {f}: {b.size} bytes, whole-file hash {if ok then "matches the server's" else "DIFFERS from the server's (or the server has grown: sync first)"}"
    return ok

def mirrorUsage : String := "usage: mochi mirror DIR --remote URL [--verify]\n"

def mirrorMain (args : List String) : IO UInt32 := do
  let rec go : List String → Option String → Option String → Bool → Option String × Option String × Bool
    | [], d, u, v => (d, u, v)
    | "--remote" :: u :: r, d, _, v => go r d (some u) v
    | "--verify" :: r, d, u, _ => go r d u true
    | x :: r, _, u, v => go r (some x) u v
  let (some dir, some url, verify) := go args none none false
    | IO.eprint mirrorUsage; return 2
  let url := if url.endsWith "/" then (url.dropEnd 1).toString else url
  IO.FS.createDirAll dir
  if verify then
    let a ← verifyFile url dir "objects"
    let b ← verifyFile url dir "log"
    return if a && b then 0 else 1
  let t0 ← IO.monoMsNow
  let some go1 ← syncFile url dir "objects" | return 1
  let some go2 ← syncFile url dir "log" | return 1
  let t1 ← IO.monoMsNow
  if go1 || go2 || !(← System.FilePath.pathExists s!"{dir}/tabs/changes") ||
      !(← System.FilePath.pathExists s!"{dir}/r/state") then
    match ← R2.refresh dir with
    | .error e => IO.eprintln s!"mirror: {e}"; return 1
    | .ok (n, msg) =>
      IO.println s!"mirror: {← fileSize s!"{dir}/objects"} + {← fileSize s!"{dir}/log"} bytes, {n} changes; sync {t1 - t0} ms, {msg}"
  else
    IO.println s!"mirror: up to date ({t1 - t0} ms)"
  -- the reads may use the mirror (c/mochi_dispatch.c): it names the server it is current with
  if !(← replaceTable s!"{dir}/synced" s!"{url}\n".toUTF8) then IO.eprintln "mirror: writing synced failed"; return 1
  return 0

end Mochi.Disk
