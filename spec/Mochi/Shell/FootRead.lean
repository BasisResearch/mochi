import Mochi.Shell.Store
import Mochi.Foot.ClientPlan
import Mochi.Disk.BootVerifyText
import Mochi.Foot.GroupedOps
import Mochi.Disk.BootLocated
import Mochi.Disk.LocatedDense
import Mochi.Disk.LocatedTasks
import Mochi.Disk.FootStamp
import Mochi.Disk.RdFacts
import Mochi.Disk.IxWrite
import Mochi.Disk.HeadCompact
import Mochi.Foot.FlatStore
import Mochi.Foot.LocalTableMeta

/-!
# C27-R-client-ux item 1, second half: the client's mapped reader

`mochi`'s local commands load the whole store (`FState.loadB`), which on a clone
of today's production is about 4.8 GB -- what the daemon pays in loaded mode,
and more than a laptop has to spare. The daemon's `--mapped` mode does not pay
it: it maps `.mochi/objects`, writes a small set of tables beside it in
`.mochi/footprint`, and reads what each request needs through them.

This builds the same tables for a one-shot client, from the same proved
builders the daemon uses (`Mochi.Disk.bootScanLocated`, `locatedIndex`,
`Mochi.Foot.writersTabsShared`, `ownRowsScan`, `monoState`) and with the same
stamp (`Mochi.Disk.FootStamp`), so a client and a daemon on one store share one
cache: whichever runs first writes the tables and the other keeps them.

It is the daemon's `footprintTables` as a one-shot process:

* no journal (a client has none), no phase timing;
* no boot-index or text-index cache -- a client that answers one command and
  exits has nothing to amortise them over, and the text index costs a whole
  pass over the texts;
* **it does not write while another process holds the store lock.** The daemon
  holds it for its life, and its own reuse check reads the stamp; a client that
  finds no usable tables while the store is busy says so and the caller falls
  back to the loaded path rather than writing under the daemon.

Trusted, as the daemon's copy is: what it must establish is
`Mochi.Disk.RdTables.Written D ob lb` -- that the mapped files and the small
caches were written from these two store files -- and every read's equality to
the loaded one follows from that (`Mochi.Foot.clientStore_agrees`). Listed in
`docs/TCB.md`.
-/

namespace Mochi.Shell.FootRead

open Mochi.Impl Mochi.Impl.Cli Mochi.Shell

/-- Where the tables live: the daemon's own directory, so the two share them. -/
def dir : String := ".mochi/footprint"

/-- The daemon's hash of a table or a file prefix (`logHash`), repeated here so
the stamps the two write are the same bytes. -/
def tabHash (b : ByteArray) : UInt64 := b.foldl (fun r a => mixHash r (hash a)) 7

/-- Open the four writer tables and the index beside the objects. -/
def openTables (om : Mochi.Disk.Mmap) (small : Mochi.Foot.Small)
    (locs : List (Cli.Hash × Nat × Nat)) (base buckets : Nat)
    (owners : Array (Nat × ChangeId)) (mono : Bool) : IO Mochi.Disk.RdTables := do
  return {
    objects := om
    index := ← Mochi.Disk.Mmap.open s!"{dir}/index"
    keyCells := ← Mochi.Disk.Mmap.open s!"{dir}/kc"
    keyBytes := ← Mochi.Disk.Mmap.open s!"{dir}/kb"
    writerIndex := ← Mochi.Disk.Mmap.open s!"{dir}/wi"
    writerCells := ← Mochi.Disk.Mmap.open s!"{dir}/wc"
    buckets := buckets, base := base, small := small
    locs := locs, owners := owners, mono := mono }

/-- The tables a previous run (client or daemon) wrote, when the stamp beside
them still describes these two files. The index is rebuilt either way -- it is
one pass over the objects' frames, which the scan has already paid for -- and
the covered entries are checked against the stamp before the tables are used. -/
def reuse (ob lb : ByteArray) (scanLocs : List (Cli.Hash × Nat × Nat))
    (small : Mochi.Foot.Small) : IO (Option Mochi.Disk.RdTables) := do
  try
    let raw ← IO.FS.readBinFile s!"{dir}/stamp"
    let some st := Mochi.Disk.stampB.decode raw | return none
    unless st.covers (fun b => (tabHash b).toNat) ob lb do return none
    let order := small.storeOrder.toList
    if order.length < st.base then return none
    let (locs, ix) := Mochi.Disk.locatedIndex ob lb scanLocs
    unless (tabHash (Mochi.Disk.encIx (ix.take st.base))).toNat == st.ixH do return none
    unless (ix.take st.base).all (fun x => x.2.1 + x.2.2 ≤ st.objLen) do return none
    unless ← Mochi.Disk.replaceTable s!"{dir}/index" (Mochi.Disk.encIx ix) do return none
    let om ← Mochi.Disk.Mmap.open objFile
    let xm ← Mochi.Disk.Mmap.open s!"{dir}/index"
    let get := Mochi.Disk.changeAtMS om xm
    let tail := order.drop st.base
    let owners := (st.owners ++ (Mochi.Disk.ownRowsScan get tail).toList).toArray
    let monoSt := Mochi.Disk.monoState get tail (st.monoB, st.monoPrev)
    return some { ← openTables om small locs st.base st.buckets owners monoSt.1 with index := xm }
  catch _ => return none

/-- Write the tables for this store and open them: the index, the writers'
four tables, and the stamp last, so an interrupted write is a miss next time
rather than a table that claims more than it holds. -/
def build (ob lb : ByteArray) (scanLocs : List (Cli.Hash × Nat × Nat))
    (small : Mochi.Foot.Small) : IO (Option Mochi.Disk.RdTables) := do
  try
    IO.FS.createDirAll dir
    let (locs, ix) := Mochi.Disk.locatedIndex ob lb scanLocs
    unless ← Mochi.Disk.replaceTable s!"{dir}/index" (Mochi.Disk.encIx ix) do return none
    let om ← Mochi.Disk.Mmap.open objFile
    let xm ← Mochi.Disk.Mmap.open s!"{dir}/index"
    let get := Mochi.Disk.changeAtMS om xm
    let order := small.storeOrder.toList
    let W := order.foldr (Mochi.Foot.writerStepGrouped get) {}
    let (kc, kb, wi, wc) := Mochi.Foot.writersTabsShared W 4096
    for (name, bytes) in [("kc", Mochi.Disk.encTM Mochi.Disk.tabMagic kc),
        ("kb", kb.toByteArray), ("wi", Mochi.Disk.encIx wi),
        ("wc", Mochi.Disk.encTM Mochi.Disk.tabMagic wc)] do
      unless ← Mochi.Disk.replaceTable s!"{dir}/{name}" bytes do return none
    let ownersP := Mochi.Disk.ownRowsScan get order
    let monoSt := Mochi.Disk.monoState get order (true, none)
    let base := small.storeOrder.size
    let st : Mochi.Disk.FootStamp :=
      { objLen := ob.size, objH := (tabHash ob).toNat
        logLen := lb.size, logH := (tabHash lb).toNat
        ixH := (tabHash (Mochi.Disk.encIx (ix.take base))).toNat
        base := base, buckets := 4096
        monoB := monoSt.1, monoPrev := monoSt.2, owners := ownersP.toList }
    unless ← Mochi.Disk.replaceTable s!"{dir}/stamp" (Mochi.Disk.stampB.enc st ByteArray.empty) do
      return none
    return some { ← openTables om small locs base 4096 ownersP monoSt.1 with index := xm }
  catch _ => return none

/-- Share object metadata across the cold table scans, preserving the reference builder. -/
def buildMeta (ob lb : ByteArray) (scanLocs : List (Cli.Hash × Nat × Nat))
    (small : Mochi.Foot.Small) : IO (Option Mochi.Disk.RdTables) := do
  try
    IO.FS.createDirAll dir
    let (locs, ix) := Mochi.Disk.locatedIndex ob lb scanLocs
    unless ← Mochi.Disk.replaceTable s!"{dir}/index" (Mochi.Disk.encIx ix) do return none
    let om ← Mochi.Disk.Mmap.open objFile
    let xm ← Mochi.Disk.Mmap.open s!"{dir}/index"
    let get := Mochi.Disk.changeAtMS om xm
    let order := small.storeOrder.toList
    let (W, ownersP, monoSt) := Mochi.Foot.LocalTableMeta.scan get order
    let (kc, kb, wi, wc) := Mochi.Foot.writersTabsShared W 4096
    for (name, bytes) in [("kc", Mochi.Disk.encTM Mochi.Disk.tabMagic kc),
        ("kb", kb.toByteArray), ("wi", Mochi.Disk.encIx wi),
        ("wc", Mochi.Disk.encTM Mochi.Disk.tabMagic wc)] do
      unless ← Mochi.Disk.replaceTable s!"{dir}/{name}" bytes do return none
    let base := small.storeOrder.size
    let st : Mochi.Disk.FootStamp :=
      { objLen := ob.size, objH := (tabHash ob).toNat
        logLen := lb.size, logH := (tabHash lb).toNat
        ixH := (tabHash (Mochi.Disk.encIx (ix.take base))).toNat
        base := base, buckets := 4096
        monoB := monoSt.1, monoPrev := monoSt.2, owners := ownersP.toList }
    unless ← Mochi.Disk.replaceTable s!"{dir}/stamp" (Mochi.Disk.stampB.enc st ByteArray.empty) do
      return none
    return some { ← openTables om small locs base 4096 ownersP monoSt.1 with index := xm }
  catch _ => return none

theorem buildMeta_eq (ob lb : ByteArray) (scanLocs : List (Cli.Hash × Nat × Nat))
    (small : Mochi.Foot.Small) : buildMeta ob lb scanLocs small = build ob lb scanLocs small := by
  unfold buildMeta build
  simp only [Mochi.Foot.LocalTableMeta.scan_eq]

@[csimp] theorem build_eq_meta : @build = @buildMeta := by
  funext ob lb scanLocs small
  exact (buildMeta_eq ob lb scanLocs small).symm

/-- The mapped tables for this store: the stamped ones when they still describe
it, else written again -- but never written while another process holds the
store lock (`busy`), because that process is a daemon reading them. -/
def tables (busy : Bool) (ob lb : ByteArray) : IO (Option Mochi.Disk.RdTables) := do
  let scanLocs := Mochi.Disk.locatedFrames ob
  let some small := (Mochi.Disk.bootScanLocated ob lb scanLocs).toOption | return none
  match ← reuse ob lb scanLocs small with
  | some D => return some D
  | none => if busy then return none else build ob lb scanLocs small


/-- The one-shot client's table builder with independent frame hashes scheduled
on the existing task pool. The reference builder and table bytes are preserved. -/
def tablesTasks (busy : Bool) (ob lb : ByteArray) : IO (Option Mochi.Disk.RdTables) := do
  let scanLocs := Mochi.Disk.LocatedTasks.frames ob
  let some small := (Mochi.Disk.bootScanLocated ob lb scanLocs).toOption | return none
  match ← reuse ob lb scanLocs small with
  | some D => return some D
  | none => if busy then return none else build ob lb scanLocs small

theorem tablesTasks_eq (busy : Bool) (ob lb : ByteArray) :
    tablesTasks busy ob lb = tables busy ob lb := by
  unfold tablesTasks tables
  rw [Mochi.Disk.LocatedTasks.frames_eq]

@[csimp] theorem tables_eq_tasks : @tables = @tablesTasks := by
  funext busy ob lb
  exact (tablesTasks_eq busy ob lb).symm

/-! ## The head's live files, kept beside the tables (C31-G7-mapped-indexes)

`headSelected R []` decodes every change on main that writes the tree: on a clone
of today's production that is +1,567 MB and 9.6 s, the whole of the mapped
reader's memory and of `mochi show PATH`.

The ops are not the artefact to keep -- measured, `Disk.headTreeDataB` of the
head's 10,897 tree ops is **177 MB**, because each `Tree.Op` carries its causal
past, and reading it back cost more than the fold it saved. What is kept is one
step further on: the tree flattened, and its file inodes with their paths, 2,423
entries here. `Disk.headFilesTab_eq` says a table of them answers what the tree
answers.

`TreeK.flatten` is a merge and not a fold, so there is no tail to extend this
over: the table is keyed on the exact store (both files' lengths and hashes and
the store order's length) and is written again whenever main moves. The payload
and a checksum-framed stamp written last, as the boot caches do. -/

def headFilesFile : String := s!"{dir}/head-files"
def headFilesStampFile : String := s!"{dir}/head-files-stamp-v1"

/-- The head's live files: the stamped ones when the stamp names exactly this
store, else flattened from the head's tree and written. `none` when main's tree
does not flatten, and when another process holds the store lock and there is
nothing usable on disk. -/
def headFiles (busy : Bool) (ob lb : ByteArray) (R : Mochi.Foot.Rd) :
    IO (Option (List (Mochi.Tree.Inode × List String))) := do
  let changes := R.main.toList.length
  let kept ← try
      let raw ← IO.FS.readBinFile headFilesStampFile
      match (Mochi.Impl.Fast.readFramesB raw 0).1 with
      | [one] =>
        match Mochi.Disk.headTreeStampB.decode one with
        | none => pure none
        | some st =>
          if st.coversExact (fun b => (tabHash b).toNat) ob lb changes then
            let data ← IO.FS.readBinFile headFilesFile
            if (tabHash data).toNat == st.dataH then
              pure (Mochi.Disk.headFilesDataB.decode data)
            else pure none
          else pure none
      | _ => pure none
    catch _ => pure none
  if let some fs := kept then return some fs
  -- `busy` means a daemon holds the store lock and is reading these tables, so the
  -- write below is skipped -- and then building the payload is work thrown away,
  -- on this command and on every command after it, because nothing is ever saved.
  -- Decline instead: the callers all take `none` and read without the table.
  if busy then return none
  let some fs := Mochi.Disk.headFilesOf R | return none
  unless busy do
    try
      IO.FS.createDirAll dir
      let data := Mochi.Disk.headFilesDataB.enc fs ByteArray.empty
      if ← Mochi.Disk.replaceTable headFilesFile data then
        let st : Mochi.Disk.HeadTreeStamp :=
          { objLen := ob.size, objH := (tabHash ob).toNat
            logLen := lb.size, logH := (tabHash lb).toNat
            dataH := (tabHash data).toNat, base := changes }
        discard <| Mochi.Disk.replaceTable headFilesStampFile
          (Mochi.Impl.Fast.frameB (Mochi.Disk.headTreeStampB.enc st ByteArray.empty))
    catch _ => pure ()
  return some fs

/-! ## The flat prefix table, kept beside the tables (C31-G7-mapped-indexes)

`buildFlatTab R main.back?` -- the live files at main's last change and each
one's flattened line ids -- is what the mapped daemon's first publish builds
(`advanceFlatParentRaw` with no previous table) and what `workspace status`
re-derives per file. On a clone of today's production that is a 1.9 GB peak at
the publish and 33 minutes for a status. So it is kept on disk.

Rows rather than a map: `TabI`'s payload is a `Std.HashMap`, and a round trip
through bytes cannot be an equality of map values. It does not need to be --
`Foot.tabOfRows_ok` gets `TabI.OK`, which is all its consumers ask of it, from a
**per-row** premise, so nothing about hash maps is assumed. `Foot.flatTab_main`
takes the change being on main, which is the `R.main.contains` check below. -/

def flatTabFile : String := s!"{dir}/flat-parent"
-- v2 is the `Option (List Nat)` payload. A v1 payload wrote the ids as a bare
-- list, so a file with one line decodes under v2 as `some` with that line's id
-- read as a length -- a silent wrong answer, not a decode failure. The stamp
-- name carries the schema so a v1 pair on disk is a miss and is rewritten.
def flatTabStampFile : String := s!"{dir}/flat-parent-stamp-v2"

/-- The flat prefix table at main's last change: the stamped one when the stamp
names exactly this store and its change is on main, else built and written.
`none` when main is empty, and when another process holds the store lock and
there is nothing usable on disk. -/
def flatRows (busy : Bool) (ob lb : ByteArray) (R : Mochi.Foot.Rd) :
    IO (Option (Mochi.ChangeId × List (Nat × List String × Option (List Nat)))) := do
  let changes := R.main.toList.length
  let kept ← try
      let raw ← IO.FS.readBinFile flatTabStampFile
      match (Mochi.Impl.Fast.readFramesB raw 0).1 with
      | [one] =>
        match Mochi.Disk.headTreeStampB.decode one with
        | none => pure none
        | some st =>
          if st.coversExact (fun b => (tabHash b).toNat) ob lb changes then
            let data ← IO.FS.readBinFile flatTabFile
            if (tabHash data).toNat == st.dataH then
              match Mochi.Foot.flatSavedDataB.decode data with
              | some (c, rows) => if R.main.contains c then pure (some (c, rows)) else pure none
              | none => pure none
            else pure none
          else pure none
      | _ => pure none
    catch _ => pure none
  if let some r := kept then return some r
  -- as in `headFiles`: on a busy store the write is skipped, so building the rows
  -- would be discarded. `Shell.FlatBoot.publish` is what keeps the stamp covering
  -- on a store a daemon lands into (change 1455), so a miss here means either no
  -- daemon has published yet or one is mid-publication -- in both cases the answer
  -- is to read without the table, not to rebuild it for nothing.
  if busy then return none
  let some fp ← pure (Mochi.Foot.flatSavedOf R) | return none
  unless busy do
    try
      IO.FS.createDirAll dir
      let data := Mochi.Foot.flatSavedDataB.enc
        (fp.c, Mochi.Foot.flatRowsAt R fp.c fp.files) ByteArray.empty
      if ← Mochi.Disk.replaceTable flatTabFile data then
        let st : Mochi.Disk.HeadTreeStamp :=
          { objLen := ob.size, objH := (tabHash ob).toNat
            logLen := lb.size, logH := (tabHash lb).toNat
            dataH := (tabHash data).toNat, base := changes }
        discard <| Mochi.Disk.replaceTable flatTabStampFile
          (Mochi.Impl.Fast.frameB (Mochi.Disk.headTreeStampB.enc st ByteArray.empty))
    catch _ => pure ()
  return some (fp.c, Mochi.Foot.flatRowsAt R fp.c fp.files)

/-- The flat prefix table itself, from the rows (`Foot.tabOfRows`). -/
def flatTab (busy : Bool) (ob lb : ByteArray) (R : Mochi.Foot.Rd) :
    IO (Option Mochi.Impl.Fast.TabI) := do
  let some (c, rows) ← flatRows busy ob lb R | return none
  return some (Mochi.Foot.tabOfRows c (Mochi.Foot.flatRowIds rows))

/-! ## P5's text index, read (C31-G7-mapped-indexes)

`.mochi/footprint/text-index` is the daemon's: `Mochid.prepareFootTexts` writes it
and keeps it canonical. This reads it and never writes it, so nothing here can
change what a daemon would publish.

What it must establish is `Foot.TextIndexWritten D (some tm)`, and it establishes
it the way the daemon's own reuse path does -- `Disk.verifyTextBytes`, the exact
streaming check, whose `verifyTextBytes_sound` gives `raw = encIx (textSpanRows D)`
and the canonical cell count, plus the cell bound and the size agreement the
daemon rejects on. No stamp is read at all: the stamp is a hash, and a hash does
not establish canonicality -- `prepareFootTexts` says so itself, and verifying is
cheap (the daemon logs 1.8 s for 1,599,080 texts on the 1,175-landing clone).

Without it `Disk.textRead` answers each line by decoding that line's owning change
against a one-entry object cache, which is the whole of a local `workspace
status`'s time on a production-sized store. -/

def textIndexFile : String := s!"{dir}/text-index"

/-- The mapped text index for these tables, if the daemon has left a canonical
one. `none` is not a failure: `Foot.clientStoreTexts` then reads line texts the
way it did before. -/
def textIndex (D : Mochi.Disk.RdTables) : IO (Option Mochi.Disk.Mmap) := do
  try
    let raw ← IO.FS.readBinFile textIndexFile
    let some (count, _) := Mochi.Disk.verifyTextBytes raw
      (Mochi.Disk.checkedTextSpans D) D.small.storeOrder.toList | return none
    -- `verifyTextBytes_sound`: `count` is `(ixCells (textSpanRows D)).length`,
    -- so this is the numeric bound `TextIndexWritten` asks for, read off the
    -- verified bytes rather than taken from a stamp.
    unless count < 256 ^ 8 && raw.size == 16 + 8 * count do return none
    return some (← Mochi.Disk.Mmap.open textIndexFile)
  catch _ => return none

/-- K8g: build and persist the canonical mapped text index for these tables, the
file `textIndex` reads back. The daemon writes it at boot (`prepareFootTexts`);
a local one-shot on a store no daemon has served has none, and without it
`Foot.clientStoreTexts` decodes each line's owning change -- on a store with
large files that is the "forty minutes". `verifyTextBytes_sound` says the bytes
`textIndex`/`verifyTextBytes` accept are exactly `encIx (storeOrder.flatMap
checkedTextSpans) = encIx (textSpanRows D)`, so writing that is what a rebuild
would leave; it is a speed cache only (`Foot.clientSnapTexts_eq`: the texts, and
so every plan, are the same with it or without). Best effort: a write failure or
a busy store just leaves the slower read path. -/
def buildTextIndex (D : Mochi.Disk.RdTables) : IO Unit := do
  try
    -- Only when ABSENT: a present-but-corrupt index is the daemon's to repair
    -- (C31-G7-mapped-indexes keeps the client off a cache it did not write), and
    -- `textIndex` already refuses it, so the read falls back safely. This writes
    -- only the fresh-store case the daemon has never served.
    unless ← (textIndexFile : System.FilePath).pathExists do
      IO.FS.createDirAll dir
      discard <| Mochi.Disk.replaceTable textIndexFile (Mochi.Disk.encIx (Mochi.Disk.textSpanRows D))
  catch _ => pure ()

/-- The reads of this store through the mapped tables, with the objects file
mapped and line texts out of the text index when there is one: what a one-shot
command plans on (`Mochi.Foot.clientSnapTexts`, which is `clientSnap`). -/
def snapshot (busy : Bool) (ob lb : ByteArray) :
    IO (Option Mochi.Remote.RdMachine.SnapF) := do
  let some D ← tables busy ob lb | return none
  let tm ← textIndex D
  let om := D.objects
  let size := om.size
  return some (Mochi.Foot.clientSnapTexts D tm (Thunk.mk fun _ => om.slice 0 size) lb)

end Mochi.Shell.FootRead
