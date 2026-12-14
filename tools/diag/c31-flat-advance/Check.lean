import Mochi.Shell.FootRead
import Mochi.Foot.FlatIncremental
import Mochi.Foot.ReaderIxFuse

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot Mochi.Disk

def measureTab (label : String) (run : Unit → TabI) : IO TabI := do
  let start ← IO.monoMsNow
  let t := run ()
  let entries := t.m.toList
  let lines := entries.foldl (fun n x => n+x.2.length) 0
  IO.println s!"{label} ms={(← IO.monoMsNow)-start} base={t.c} files={entries.length} lines={lines}"
  return t

def appendLand (st : FState) (o : CObj) : Option FState := do
  let (h, objs) ← st.objs.putObj cobjC o
  let submitted ← ({st with objs := objs} : FState).submit o
  let landed ← submitted.land o.id
  return {landed with log := st.log ++ [.submit h, .land o.id]}

def tiny : IO UInt32 := do
  let changes : List CObj :=
    [⟨1, [], [], ⟨"seed", "one file"⟩,
      [.tree 1 (.mk .root "a" .file), .line "f" ["1"] 2 (.ins .start .stop)], [(2,"a".toUTF8)]⟩,
     ⟨2, [1], [], ⟨"linear", "add file and edit"⟩,
      [.tree 10 (.mk .root "b" .file), .line "f" ["10"] 11 (.ins .start .stop),
        .line "f" ["1"] 12 (.ins (.atom 2) .stop)], [(11,"b".toUTF8),(12,"x".toUTF8)]⟩,
     ⟨3, [2], [], ⟨"linear", "remove file"⟩, [.tree 20 (.rm 1)], []⟩,
     ⟨4, [1], [], ⟨"fork", "old base without headIs"⟩,
      [.line "f" ["1"] 30 (.ins (.atom 2) .stop)], [(30,"fork".toUTF8)]⟩,
     ⟨5, [3,4], [], ⟨"merge", "two parents"⟩, [], []⟩,
     ⟨6, [5], [], ⟨"linear", "unchanged tree after fork"⟩,
      [.line "f" ["10"] 40 (.ins (.atom 11) .stop)], [(40,"tail".toUTF8)]⟩]
  let mut st : FState := default
  let mut old : Option TabI := none
  let mut files : Option (Nat × List Nat) := none
  let mut errors := 0
  let mut checks := 0
  for o in changes do
    let some next := appendLand st o | throw (IO.userError s!"fixture refused {o.id}")
    st := next
    let R := Rd.ofState st
    let cache := makeKeys R.obj R.storeOrder.toList
    let baseline := buildFlatTab R o.id
    let order := flatFilesIncremental cache R files o.id
    for memo in [none, old, old.map fun t => {t with m := {}}] do
      let got := buildFlatIncrementalFiles cache R memo o.id order
      if got.c != baseline.c || got.m.toList != baseline.m.toList then errors := errors+1
      checks := checks+1
    if o.id == 2 && !(baseline.m.contains 10) then throw (IO.userError "new file not present")
    if o.id == 3 && baseline.m.contains 1 then throw (IO.userError "removed file survived")
    if o.id == 4 && st.headIs.isSome then throw (IO.userError "fixture did not lose headIs")
    old := some baseline
    files := some (o.id, order)
  IO.println s!"tiny cases {checks}, mismatches {errors}"
  return if errors == 0 then 0 else 1

/-- Prepare a genuine byte-prefix store on a scratch copy, before timing it.
The objects stay intact; only the already canonical log prefix is retained.
This does not manufacture a reader by editing its main array. -/
def linearPrefix (store : String) : IO UInt32 := do
  IO.Process.setCurrentDir store
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let some small := (bootScanLocated ob lb (locatedFrames ob)).toOption
    | throw (IO.userError "prefix scan failed")
  let pairs := small.main.toList.zip (small.main.toList.drop 1)
  let some (parent, child) := pairs.reverse.find? (fun (p,c) => small.deps.getD c [] == [p])
    | throw (IO.userError "no linear adjacent landing")
  let records := small.logRev.reverse
  let some k := records.findIdx? (· == .land child) | throw (IO.userError "landing absent from log")
  let bytes := (writeRecords Codec.bytes (records.take (k+1))).toByteArray
  unless bytes == lb.extract 0 bytes.size do throw (IO.userError "log prefix not byte exact")
  IO.FS.writeBinFile ".mochi/log" bytes
  IO.println s!"actual log prefix parent={parent} child={child} bytes={bytes.size} original={lb.size}"
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["--tiny"] then return ← tiny
  if let ["--make-linear-prefix", store] := args then return ← linearPrefix store
  let [store] := args | throw (IO.userError "usage: check STORE")
  IO.Process.setCurrentDir store
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let some D ← Mochi.Shell.FootRead.tables false ob lb | throw (IO.userError "not a clean mapped store")
  let get := changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let deps := depIndex get tabs.op.order
  let data := preparedRunDataWith D none tabs.op tabs.anc deps tabs.keyCache tabs.cols
  let cache := data.keys
  let R := snapshotKeysReader cache data.store.reads
  let n::p::_ := R.main.toList.reverse | throw (IO.userError "need two landings")
  IO.println s!"main={R.main.size} headIs={R.headIs} child={n} deps={cachedDeps cache R n} parent={p}"
  let oldFiles := flatFilesRd R p
  IO.println s!"old-file-order count={oldFiles.length}"
  let old ← measureTab "old-preparation" fun _ => buildFlatIncrementalFiles cache R none p oldFiles
  let baseline ← measureTab "batch" fun _ => buildFlatTab R n
  let inc ← measureTab "incremental-lines" fun _ => buildFlatIncremental cache R (some old) n
  let incFiles ← measureTab "incremental-tree-and-lines" fun _ =>
    let newFiles := flatFilesIncremental cache R (some (p, oldFiles)) n
    buildFlatIncrementalFiles cache R (some old) n newFiles
  let errors := (if baseline.c == inc.c && baseline.m.toList == inc.m.toList then 0 else 1) +
    (if baseline.c == incFiles.c && baseline.m.toList == incFiles.m.toList then 0 else 1)
  IO.println s!"mismatches {errors}"
  return if errors == 0 then 0 else 1
