import CoveLink.Sys
import Std.Async.TCP

/-!
# `cove-link xfer`: the bulk carrier of `mosshi` transfers (2026-12-16)

The link's own streams carry terminals and control well, but not bulk data: an
upload through them was bound by the holder's CPU in the proved reassembler
(0.39 MB/s, `docs/link-protocol.md`, "Pipe mode"). A transfer (`mosshi stash`,
`mosshi fetch`, `mosshi cp`) therefore uses the link for its control (who may
run what, the job, its manifest, verification, progress) and a carrier for its
bytes: AWDL (airdrop-cli) when the Macs are near, else one TCP connection over
the tailnet (WireGuard: encrypted, and only tailnet nodes can reach it).

The tailnet is shared with other people's nodes, so the connection is
admitted by a one-time token: 32 random bytes the sender makes and hands to
the receiver *over the link* (as the first line of `xfer listen`'s stdin, sent
by `mosshi run`; never on a command line). The listener takes the first
connection that presents it, ignores any other, and streams what follows to
its stdout. Integrity is not the carrier's job: the transfer compares
manifests (every file's size and SHA-256) end to end, after the receiver has
written and synced them.

* `cove-link xfer listen --bind IP [--timeout SEC]`: stdin's first line is
  the token (64 hex digits). Says `mosshi-xfer listening IP:PORT` on stderr,
  then writes the payload to stdout; exits 0 at its end, 3 if no connection
  presented the token in time.
* `cove-link xfer send --to IP:PORT [--progress]`: stdin's first line is the
  token; the rest of stdin is the payload. `--progress` prints
  `{"sent": BYTES, "rate": BYTES_PER_SEC}` lines on stderr each second.
-/

namespace CoveLink.Xfer

open Std.Async Std.Net CoveLink.Sys

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- 64 hex digits as 32 bytes. -/
def parseToken (s : String) : Option ByteArray := Id.run do
  let cs := s.trimAscii.toString.toList
  if cs.length != 64 then return none
  let mut out := ByteArray.empty
  let mut rest := cs
  while true do
    match rest with
    | a :: b :: t =>
      match hexVal a, hexVal b with
      | some x, some y => out := out.push (x * 16 + y).toUInt8; rest := t
      | _, _ => return none
    | _ => break
  return some out

/-- Equal, looking at every byte whatever the answer (no early exit). -/
def ctEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut d : UInt8 := 0
  for i in [0:a.size] do d := d ||| (a[i]! ^^^ b[i]!)
  return d == 0

def readToken : IO ByteArray := do
  let line ← (← IO.getStdin).getLine
  match parseToken line with
  | some t => return t
  | none => throw (IO.userError "xfer: stdin's first line must be the token (64 hex digits)")

/-- Read exactly `n` bytes from the connection (fewer only at its end). -/
partial def recvExactly (c : TCP.Socket.Client) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  match ← (c.recv? (n - acc.size).toUInt64).block with
  | some b => if b.isEmpty then return acc else recvExactly c n (acc ++ b)
  | none => return acc

def listen (bind : String) (timeoutSec : Nat) : IO UInt32 := do
  let tok ← readToken
  let some ip := IPv4Addr.ofString bind | IO.eprintln s!"xfer: bad address {bind}"; return 2
  let srv ← TCP.Socket.Server.mk
  srv.bind (.v4 ⟨ip, 0⟩)
  srv.listen 8
  let port := match ← srv.getSockName with
    | .v4 a => a.port
    | .v6 a => a.port
  IO.eprintln s!"mosshi-xfer listening {bind}:{port}"
  (← IO.getStderr).flush
  -- No connection with the token in time: give up (the sender has its own deadline).
  let deadline := (← IO.monoMsNow) + timeoutSec * 1000
  let won ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) do
    while (← IO.monoMsNow) < deadline do
      IO.sleep 500
      if ← won.get then return
    unless ← won.get do
      IO.eprintln "mosshi-xfer: no sender came"
      IO.Process.exit 3
  let out ← IO.getStdout
  repeat
    let c ← (srv.accept).block
    let t ← try recvExactly c 32 catch _ => pure .empty
    unless ctEq t tok do
      try (c.shutdown).block catch _ => pure ()
      continue
    won.set true
    let mut n := 0
    repeat
      match ← (c.recv? (1024 * 1024)).block with
      | some b =>
        if b.isEmpty then break
        out.write b
        n := n + b.size
      | none => break
    out.flush
    IO.eprintln s!"mosshi-xfer received {n} bytes"
    try (c.shutdown).block catch _ => pure ()
    return 0
  return 1

def send (target : String) (progress : Bool) : IO UInt32 := do
  let tok ← readToken
  let some (ip, port) := (match target.splitOn ":" with
    | [h, p] => match IPv4Addr.ofString h, p.toNat? with
      | some a, some n => if n < 65536 then some (a, n.toUInt16) else none
      | _, _ => none
    | _ => none) | IO.eprintln s!"xfer: bad address {target}"; return 2
  let c ← TCP.Socket.Client.mk
  (c.connect (.v4 ⟨ip, port⟩)).block
  (c.send tok).block
  let inp ← IO.getStdin
  let t0 ← IO.monoMsNow
  let mut n := 0
  let mut lastAt := t0
  let mut lastN := 0
  repeat
    let b ← inp.read (1024 * 1024)
    if b.isEmpty then break
    (c.send b).block
    n := n + b.size
    if progress then
      let now ← IO.monoMsNow
      if now - lastAt ≥ 1000 then
        IO.eprintln s!"\{\"sent\": {n}, \"rate\": {(n - lastN) * 1000 / (now - lastAt)}}"
        lastAt := now
        lastN := n
  (c.shutdown).block
  -- Wait for the listener to close its end: it has read everything.
  let _ ← try recvExactly c 1 catch _ => pure .empty
  let ms := max 1 ((← IO.monoMsNow) - t0)
  if progress then IO.eprintln s!"\{\"sent\": {n}, \"rate\": {n * 1000 / ms}, \"done\": true}"
  return 0

end CoveLink.Xfer
