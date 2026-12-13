import Mochi.Remote.PullB

/-! Pull's byte-for-byte check and an isolated resident-memory measurement.
The measured process reads the raw files and never constructs FState. Run the
large reference comparison separately: its byte lists are intentionally large. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote

namespace P7bCheck

def memoryKB (field : String) : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith field then
      return ((line.drop field.length).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

def measure (f : Unit → ByteArray) : IO (ByteArray × Nat × Nat) := do
  let before ← memoryKB "VmRSS:"
  let peak ← IO.mkRef before
  let active ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← active.get do
      peak.set (max (← peak.get) (← memoryKB "VmRSS:"))
      IO.sleep 1) .dedicated
  let start ← IO.monoMsNow
  let result ← IO.mkRef (f ())
  let p ← result.get
  let after ← memoryKB "VmRSS:"
  let elapsed := (← IO.monoMsNow) - start
  active.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "memory sampler failed")
  return (p, max after (← peak.get) - before, elapsed)

def fixtures : IO Nat := do
  let mut bad := 0
  for (o, l) in [(ByteArray.empty, ByteArray.empty),
      (⟨#[0, 255, 128, 42]⟩, ⟨#[3, 1, 255]⟩),
      ((List.replicate 300 17).toByteArray, (List.replicate 130 29).toByteArray)] do
    for n in [0, 1, o.size / 2, o.size - 1, o.size, o.size + 1] do
      for h in [objHashB (PullB.takeBytes o n), [0]] do
        for log in [[], (l.extract 0 (l.size / 2)).toList, l.toList, [255]] do
          let r := pullReply n h log o.toList l.toList
          let a := PullB.answer n h log o l
          for v in [0, version, 255] do
            unless eqB (PullB.bytes v a) (respForB v r) do bad := bad + 1
            let rt := Http.Route.proto [v] false
            unless eqB (PullB.render rt a) (renderB rt r) do bad := bad + 1
  IO.println s!"fixtures mismatches {bad}"
  return bad

def request (kind : String) (o l : ByteArray) : IO (Nat × Bytes × Bytes) := do
  let emptyHash := objHashB .empty
  match kind with
  | "clone" => return (0, emptyHash, [])
  -- These retain a nearly full copied suffix or hash prefix, plus the full
  -- request log. Clone/current share a full slice and miss these peaks.
  | "near-start" =>
    let n := min 1 o.size
    return (n, objHashB (PullB.takeBytes o n), l.toList)
  | "near-end" =>
    let n := o.size - 1
    return (n, objHashB (PullB.takeBytes o n), l.toList)
  | "half" =>
    let n := o.size / 2
    return (n, objHashB (PullB.takeBytes o n), (l.extract 0 (l.size / 2)).toList)
  | "current" => return (o.size, objHashB o, l.toList)
  | "bad-hash" => return (o.size, [0], [])
  | "bad-length" => return (o.size + 1, emptyHash, [])
  | "bad-log" => return (0, emptyHash, [(l.data[0]?.getD 0) + 1])
  | _ => throw (IO.userError "case: clone|near-start|half|near-end|current|bad-hash|bad-length|bad-log")

def run (store kind : String) (oracle : Bool) : IO UInt32 := do
  let mut bad ← fixtures
  let o ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let l ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let (n, h, log) ← request kind o l
  let rt := Http.Route.proto [version] false
  let (wire, growth, elapsed) ← measure fun _ => PullB.renderReply rt n h log o l
  IO.println s!"cove/{kind}: input {o.size + l.size} bytes; HTTP reply {wire.size} bytes; {elapsed} ms; sampled RSS growth {growth} kB"
  IO.println s!"native process peak {(← memoryKB "VmHWM:")} kB; no FState or loaded oracle"
  (← IO.getStdout).flush
  if oracle then
    let expected ← IO.mkRef (renderB rt (pullReply n h log o.toList l.toList))
    unless eqB wire (← expected.get) do bad := bad + 1
    IO.println s!"Cove full HTTP byte comparison mismatches {bad}"
    IO.println s!"oracle process peak {(← memoryKB "VmHWM:")} kB"
    IO.println s!"mismatches {bad}"
  else
    IO.println "isolated native measurement; large reference is not evaluated"
  return if bad == 0 then 0 else 1

end P7bCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--measure", store, kind] => P7bCheck.run store kind false
  | ["--oracle", store, kind] => P7bCheck.run store kind true
  | ["--fixtures"] => return if (← P7bCheck.fixtures) == 0 then 0 else 1
  | _ => IO.eprintln "usage: footcheck_p7b --measure|--oracle STORE CASE | --fixtures"; return 1
