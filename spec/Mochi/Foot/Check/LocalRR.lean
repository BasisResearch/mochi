import Mochi.Foot.TreeQuerySnapshots
import Mochi.Foot.LocalRRQueries
import Mochi.Foot.TreeQueryCold
import Mochi.Shell.LocalLandRead
import Mochi.Shell.LocalLandTexts

/-! Private-store differential driver for complete compact-root and file
snapshot values, including historical changes and outside-main IDs. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk Mochi.Foot

namespace LocalRRReaderCheck

def eqRC : FRC → FRC → Bool
  | .tree a ha, .tree b hb =>
    (a.toList.map fun o => (o.id,trawC.enc o.raw,o.past)) ==
      (b.toList.map fun o => (o.id,trawC.enc o.raw,o.past)) &&
      ha.toList.mergeSort (· ≤ ·) == hb.toList.mergeSort (· ≤ ·)
  | .lines a, .lines b =>
    a.opsRev == b.opsRev && a.has.toList == b.has.toList && a.verts.toList == b.verts.toList &&
    a.edgesRev == b.edgesRev && a.inc.toList == b.inc.toList && a.dead.toList == b.dead.toList &&
    a.dels.toList == b.dels.toList
  | _,_ => false

def peakKB : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith "VmHWM:" then
      return (((line.drop 6).trimAscii.toString.splitOn " ").filter (· != "")).head!.toNat!
  return 0

def run (mode out : String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let some tables ← Mochi.Shell.FootRead.tables false ob lb
    | throw (IO.userError "canonical private-store tables unavailable")
  let tm ← Mochi.Shell.FootRead.landTextIndex false tables
  let built ← IO.monoMsNow
  let data := LocalRRQueries.prepare tables tm
  let R := data.source.reads
  let prepared ← IO.monoMsNow
  if mode == "flags" then
    let rows := TreeQueryCold.cold data.keys R
    IO.FS.writeFile out (reprStr (rows.map fun rs => rs.map fun (c,fs) => (c,fs.map flagName)) ++ "\n")
    let done ← IO.monoMsNow
    IO.println s!"mode {mode}, input_ms {built-start}, rows_ms {done-built}, peak_kib {← peakKB}"
    return 0
  else if mode == "roots" then
    let A := TreeQueryReader.reader data.keys R
    let B := data.queries
    let ids := R.main.toList.take 2 ++ (R.main.toList.drop (R.main.size / 2)).take 2 ++
      R.main.toList.reverse.take 2 ++ [0,R.nextId+1]
    let mut bad := if eqRC (A.head []) (B.head []) then 0 else 1
    let mut checks := 1
    for i in ids do
      checks := checks+1
      if !(eqRC (A.snap i []) (B.snap i [])) then bad := bad+1
    let tops := (B.head []).treeOps.toList
    for (f,_) in (liveFiles tops (lenientTree tops)).take 8 do
      let p := fileKey f
      if !(eqRC (A.head p) (B.head p)) then bad := bad+1
      checks := checks+1
      for i in ids.take 3 do
        checks := checks+1
        if !(eqRC (A.snap i p) (B.snap i p)) then bad := bad+1
    IO.FS.writeFile out s!"checks {checks}, mismatches {bad}\n"
    IO.println s!"checks {checks}, mismatches {bad}, peak_kib {← peakKB}"
    return if bad == 0 then 0 else 1
  else
    IO.eprintln "usage: localrr_readercheck roots|flags OUTPUT (inside a private store)"
    return 2

end LocalRRReaderCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | [mode,out] => LocalRRReaderCheck.run mode out
  | _ => IO.eprintln "usage: localrr_readercheck roots|flags OUTPUT"; return 2
