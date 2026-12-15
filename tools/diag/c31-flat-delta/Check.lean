import Mochi.Shell.FootRead
import Mochi.Foot.FlatSavedDelta
import Mochi.Foot.FlatStore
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
  let mut saved : Option FlatSaved := none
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
      let got := buildFlatDeltaFiles cache R memo o.id order
      if got.c != baseline.c || got.m.toList != baseline.m.toList then errors := errors+1
      checks := checks+1
    let savedBase := flatSavedAt R o.id
    for memo in [none,saved,saved.map fun fp => {fp with m := {}}] do
      let got := buildFlatSavedDelta cache R memo o.id
      if got.c != savedBase.c || got.files != savedBase.files || got.m.toList != savedBase.m.toList ||
          flatSavedRows got != flatRowsAt R o.id savedBase.files then
        errors := errors+1
      checks := checks+1
    saved := some savedBase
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


def tinyDocs : IO UInt32 := do
  let base : CObj := ⟨1,[],[],⟨"seed","two live lines"⟩,
    [.tree 1 (.mk .root "a" .file), .line "f" ["1"] 2 (.ins .start .stop),
      .line "f" ["1"] 3 (.ins (.atom 2) .stop)],[(2,"a".toUTF8),(3,"b".toUTF8)]⟩
  let some start := appendLand default base | throw (IO.userError "base refused")
  let old := buildFlatTab (Rd.ofState start) 1
  let patterns : List Mochi.Lines.Raw := [.ins .start .stop,.ins .start (.atom 2),
    .ins (.atom 2) (.atom 3),.ins (.atom 3) .stop,.ins (.atom 1000) .stop,
    .ins (.atom 2) (.atom 1000),.ins (.atom 999) .stop,.ins .stop .start,
    .del 2,.del 3,.del 1000,.del 999]
  let pairs := patterns.flatMap fun a => patterns.map fun b => [a,b]
  let triples := patterns.flatMap fun a => patterns.flatMap fun b => patterns.map fun c => [a,b,c]
  let sequences := [[]] ++ patterns.map (fun a => [a]) ++ pairs ++ triples
  let mut checks := 0
  let mut errors := 0
  let mut accepted := 0
  let mut refused := 0
  for raws in sequences do
    let edits := raws.zipIdx.map fun (raw,j) => CEdit.line "f" ["1"] (1000+j) raw
    let texts := raws.zipIdx.filterMap fun (raw,j) => match raw with
      | .ins .. => some (1000+j,"new".toUTF8) | .del _ => none
    let child : CObj := ⟨2,[1],[],⟨"delta","checked edit trace"⟩,edits,texts⟩
    let some st := appendLand start child | throw (IO.userError "child refused")
    let R := Rd.ofState st
    let cache := makeKeys R.obj R.storeOrder.toList
    let baseline := buildFlatTab R 2
    for memo in [none,some old,some {old with m := {}}] do
      let got := buildFlatDeltaFiles cache R memo 2 (flatFilesRd R 2)
      if got.c != baseline.c || got.m.toList != baseline.m.toList then errors := errors+1
      checks := checks+1
    match FL.docDelta R.op (st.lineIds 2 (fileKey 1)) [2,3] with
    | none => refused := refused+1
    | some d =>
      accepted := accepted+1
      if FL.flatten st.env (st.snapAt 2 (fileKey 1)).asLines != some d then errors := errors+1
      checks := checks+1
  unless accepted > 0 && refused > 0 do throw (IO.userError "edit admission branches not exercised")
  IO.println s!"doc traces={sequences.length} checks={checks} accepted={accepted} refused={refused} mismatches {errors}"
  return if errors == 0 then 0 else 1

def natListC : Codec (List Nat) := Codec.list Codec.nat
def natListB : BCodec natListC := BCodec.list BCodec.nat

def pathRowsC : Codec (List (Nat × List String)) := Codec.list (Codec.prod Codec.nat pathC)
def pathRowsB : BCodec pathRowsC := BCodec.list (BCodec.prod BCodec.nat pathB)

def tabDataC : Codec (Nat × List (Nat × List Nat)) :=
  Codec.prod Codec.nat (Codec.list (Codec.prod Codec.nat (Codec.list Codec.nat)))
def tabDataB : BCodec tabDataC :=
  BCodec.prod BCodec.nat (BCodec.list (BCodec.prod BCodec.nat (BCodec.list BCodec.nat)))

def cacheNegative : IO UInt32 := do
  let seed : CObj := ⟨1,[],[],⟨"seed","one line"⟩,
    [.tree 1 (.mk .root "a" .file),.line "f" ["1"] 2 (.ins .start .stop)],[(2,"a".toUTF8)]⟩
  let some st := appendLand default seed | throw (IO.userError "seed refused")
  let child : CObj := ⟨2,[1],[],⟨"child","disconnected live lines"⟩,
    [.line "f" ["1"] 1000 (.ins .start .stop)],[(1000,"new".toUTF8)]⟩
  let some st := appendLand st child | throw (IO.userError "child refused")
  let R := Rd.ofState st
  let fp := flatSavedAt R 2
  let round := flatSavedDataB.decode (flatSavedDataB.enc (fp.c,flatSavedRows fp) ByteArray.empty)
  let some (c,rows) := round | throw (IO.userError "row codec refused its own payload")
  let loaded := tabOfRows c (flatRowIds rows)
  IO.println s!"negative row canonical={flatFileRd R 2 1} saved={loaded.m[1]?}"
  return if flatFileRd R 2 1 == none && loaded.m[1]? == none then 0 else 1

def main (args : List String) : IO UInt32 := do
  if args == ["--cache-negative"] then return ← cacheNegative
  if args == ["--tiny"] then
    let a ← tiny
    let b ← tinyDocs
    return if a == 0 && b == 0 then 0 else 1
  if let ["--make-linear-prefix", store] := args then return ← linearPrefix store
  let (mode,store,payload,result) ← match args with
    | [store] => pure ("compare",store,"","")
    | ["--prepare-parent",store,payload] => pure ("prepare",store,payload,"")
    | ["--only",mode,store,payload,result] => pure (mode,store,payload,result)
    | _ => throw (IO.userError "usage: check STORE | --prepare-parent STORE PAYLOAD | --only batch|thin|delta|delta-tree|saved-batch|saved-delta STORE PAYLOAD RESULT")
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
  if mode == "prepare" then
    if ← (System.FilePath.mk payload).pathExists then throw (IO.userError "payload already exists")
    let start ← IO.monoMsNow
    let saved := flatSavedAt R p
    let old := saved.tab
    let rows := old.m.toList
    IO.FS.writeBinFile payload (tabDataB.enc (old.c,rows) ByteArray.empty)
    IO.FS.writeBinFile (payload++".files") (pathRowsB.enc saved.files ByteArray.empty)
    IO.println s!"old-preparation ms={(← IO.monoMsNow)-start} base={old.c} files={rows.length}"
    IO.println "parent payload written; positive entries and complete historical file order"
    return 0
  if mode != "compare" then
    let some (base,rows) := tabDataB.decode (← IO.FS.readBinFile payload)
      | throw (IO.userError "bad parent payload")
    unless base == p do throw (IO.userError "parent payload names another base")
    let old := tabOfRows base rows
    let files ← if mode == "delta-tree" || mode == "saved-delta" then do
        let some files := pathRowsB.decode (← IO.FS.readBinFile (payload++".files"))
          | throw (IO.userError "missing historical file order")
        pure files
      else pure []
    let saved ← if mode == "saved-batch" || mode == "saved-delta" then do
        let start ← IO.monoMsNow
        let fp := if mode == "saved-batch" then flatSavedAt R n else
          buildFlatSavedDelta cache R (some ⟨base,files,old.m⟩) n
        let rows := fp.m.toList
        IO.println s!"{mode} ms={(←IO.monoMsNow)-start} base={fp.c} files={rows.length} lines={rows.foldl (fun n r => n+r.2.length) 0}"
        IO.FS.writeBinFile (result++".files") (pathRowsB.enc fp.files ByteArray.empty)
        let diskRows := if mode == "saved-batch" then flatRowsAt R n fp.files else flatSavedRows fp
        IO.FS.writeBinFile (result++".rows") (flatSavedDataB.enc (fp.c,diskRows) ByteArray.empty)
        pure (some fp.tab)
      else pure none
    let got ← match saved with
      | some t => pure t
      | none => measureTab mode (fun _ =>
        if mode == "batch" then buildFlatTab R n
        else if mode == "thin" then buildFlatIncremental cache R (some old) n
        else if mode == "delta-tree" then
          buildFlatDeltaFiles cache R (some old) n (flatFilesIncremental cache R (some (base,files.map Prod.fst)) n)
        else buildFlatDelta cache R (some old) n)
    IO.FS.writeBinFile result (tabDataB.enc (got.c,got.m.toList) ByteArray.empty)
    return 0
  let oldFiles := flatFilesRd R p
  IO.println s!"old-file-order count={oldFiles.length}"
  let old ← measureTab "old-preparation" fun _ => buildFlatIncrementalFiles cache R none p oldFiles
  let baseline ← measureTab "batch" fun _ => buildFlatTab R n
  let inc ← measureTab "incremental-lines" fun _ => buildFlatIncremental cache R (some old) n
  let delta ← measureTab "delta-lines" fun _ => buildFlatDelta cache R (some old) n
  let incFiles ← measureTab "delta-tree-and-lines" fun _ =>
    let newFiles := flatFilesIncremental cache R (some (p, oldFiles)) n
    buildFlatDeltaFiles cache R (some old) n newFiles
  let errors := (if baseline.c == inc.c && baseline.m.toList == inc.m.toList then 0 else 1) +
    (if baseline.c == incFiles.c && baseline.m.toList == incFiles.m.toList then 0 else 1) +
    (if baseline.c == delta.c && baseline.m.toList == delta.m.toList then 0 else 1)
  let mut admitted := 0
  let mut rejected := 0
  let mut newOps := 0
  let fr := flatParent cache R
  if let some fr := fr then
    for (f,ids) in old.m.toList do
      if fr.writes.contains (fileKey f) then
        let ops := keyLineIds (readKeysCache R.obj cache) n (fileKey f)
        newOps := newOps+ops.length
        if (FL.docDelta R.op ops ids).isSome then admitted := admitted+1 else rejected := rejected+1
  IO.println s!"delta files admitted={admitted} refused={rejected} newOps={newOps}"
  IO.println s!"mismatches {errors}"
  return if errors == 0 then 0 else 1
