import ZipBench.Segment
import Mochi.Impl.BCodec

/-!
# `zipbench DUMP [LEVELS] [CAP]`: Mochi history through the verified codec (C28)

DUMP is a directory written by `histdump` (spec/HistDump.lean). Two layouts, each a list
of independently readable segments (`Mochi.Cold.Seg`) of at most CAP bytes (default
1 MB) of whole records:

- `order`: the change objects in store order (`order.bin`);
- `file`: each file's line texts together (`byfile.bin`, `files.tsv`), then the change
  objects without their texts (`rest.bin`).

For each layout and level (default 1,6,9): compressed size, compression speed, the
writer's check (decompress with the proved decoder and compare; failures are counted),
and the time to read everything back (decompress, then decode the records).
-/

open Mochi.Cold Mochi.Impl Zip.Native

namespace ZipBench

/-- A sequence of `encNat length ++ bytes` records. -/
partial def lenPrefixed (a : ByteArray) (i : Nat) (acc : Array ByteArray) : Array ByteArray :=
  match BCodec.decNatB a i with
  | none => acc
  | some (n, j) => if j + n ≤ a.size then lenPrefixed a (j + n) (acc.push (a.extract j (j + n))) else acc

def fileRecs (dump : String) : IO (Array ByteArray) := do
  let by_ ← IO.FS.readBinFile (dump ++ "/byfile.bin")
  let tsv ← IO.FS.readFile (dump ++ "/files.tsv")
  let mut out := #[]
  for l in (tsv.splitOn "\n").drop 1 do
    match l.splitOn "\t" with
    | [_, off, n, _] =>
      let o := off.toNat!; out := out.push (by_.extract o (o + n.toNat!))
    | _ => pure ()
  return out

/-- Whole records into segments of at most `cap` bytes (a bigger record is alone). -/
def pack (recs : Array ByteArray) (cap : Nat) : Array (Array ByteArray) := Id.run do
  let mut out := #[]; let mut cur := #[]; let mut n := 0
  for r in recs do
    if !cur.isEmpty && n + r.size > cap then
      out := out.push cur; cur := #[]; n := 0
    cur := cur.push r; n := n + r.size
  if !cur.isEmpty then out := out.push cur
  return out

def secs (ns : Nat) : Float := ns.toFloat / 1e9

/-- `x` with two decimals. -/
def fmt (x : Float) : String :=
  let c := (x * 100).round.toUInt64.toNat
  let f := toString (c % 100)
  s!"{c / 100}.{if f.length < 2 then "0" ++ f else f}"

def run (name : String) (segs : Array (Array ByteArray)) (level : UInt8) : IO Unit := do
  let mut raw := 0; let mut comp := 0
  let mut tFrame := 0; let mut tComp := 0; let mut tCheck := 0; let mut tRead := 0
  let mut bad := 0; let mut recsBack := 0
  for seg in segs do
    let recs := seg.toList.map (·.data.toList)
    let t0 ← IO.monoNanosNow
    let d ← IO.lazyPure fun _ => recsBytes recs
    let t1 ← IO.monoNanosNow
    let z ← IO.lazyPure fun _ => ZlibEncode.compress d level
    let t2 ← IO.monoNanosNow
    -- the writer's check: the proved decoder gives back exactly the input
    let ok ← IO.lazyPure fun _ => match ZlibDecode.decompressSingle z d.size with
      | .ok d' => d' == d
      | .error _ => false
    let t3 ← IO.monoNanosNow
    unless ok do bad := bad + 1
    -- reading: decompress, then decode the records
    let s : Seg := ⟨d.size, z⟩
    let t4 ← IO.monoNanosNow
    let n ← IO.lazyPure fun _ => ((readSeg s).map (·.length)).getD 0
    let t5 ← IO.monoNanosNow
    recsBack := recsBack + n
    raw := raw + d.size; comp := comp + z.size + 8
    tFrame := tFrame + (t1 - t0); tComp := tComp + (t2 - t1); tCheck := tCheck + (t3 - t2)
    tRead := tRead + (t5 - t4)
  let mb := raw.toFloat / 1e6
  IO.println s!"{name} L{level}: {segs.size} segs, {fmt mb} MB -> {fmt (comp.toFloat / 1e6)} MB (ratio {fmt (raw.toFloat / comp.toFloat)}), framing {fmt (secs tFrame)} s, compress {fmt (mb / secs tComp)} MB/s, check {fmt (secs tCheck)} s ({bad} failed), read all {fmt (secs tRead)} s, {recsBack} records back"

def main (args : List String) : IO UInt32 := do
  let dump :: rest := args | IO.eprintln "usage: zipbench DUMP [LEVELS] [CAP]"; return 2
  let levels := ((rest.headD "1,6,9").splitOn ",").map (·.toNat!.toUInt8)
  let cap := ((rest.drop 1).headD "1048576").toNat!
  let order := lenPrefixed (← IO.FS.readBinFile (dump ++ "/order.bin")) 0 #[]
  let restRecs := lenPrefixed (← IO.FS.readBinFile (dump ++ "/rest.bin")) 0 #[]
  let files ← fileRecs dump
  IO.println s!"zipbench {dump}: {order.size} change objects, {files.size} files, segments of at most {cap} bytes"
  for lv in levels do
    run "order" (pack order cap) lv
    run "file " (pack files cap ++ pack restRecs cap) lv
  return 0

end ZipBench

def main (args : List String) : IO UInt32 := ZipBench.main args
