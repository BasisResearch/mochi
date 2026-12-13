import Mochi.Disk.RdDisk
import Mochi.Foot.Derived
/-! Mapped reader differential check. Each stage is a separate process; the
resident stage never constructs FState and retains at most one decoded compact object.
Expanded heads are checked in the oracle process; --query-memory measures
their separate materialization cost and enforces the same 1 GB limit. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk Mochi.Foot
namespace FootCheckP1

def peakKB : IO Nat := do
  for l in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if l.startsWith "VmHWM:" then
      return ((l.drop 6).trimAscii.toString.splitOn " ").head!.toNat!
  return 0

structure Tables where
  ops : OpTable
  anc : Std.HashMap Nat NSet
  deps : Std.HashMap Nat (List Nat)
  writers : Std.HashMap Path (List Nat)
  main : Array Nat
  keys : Array Path

/-- Construct metadata one compact object at a time. -/
def tables (om xm : Mmap) (lb : ByteArray) : IO Tables := do
  let mut rows := #[]
  let mut order := #[]
  let mut anc : Std.HashMap Nat NSet := {}
  let mut deps : Std.HashMap Nat (List Nat) := {}
  let mut writers : Std.HashMap Path (List Nat) := {}
  for n in [0:xm.u64 8 / 3] do
    let i := cellM xm (3 * n)
    let some o := changeAtMS om xm i | throw (IO.userError s!"missing object {i}")
    order := order.push o.id
    if let some e := o.edits.head? then rows := rows.push (e.id, o.id)
    anc := ancStep anc o
    deps := deps.insert o.id o.deps
    for p in (o.edits.map (·.key)).eraseDups do
      writers := writers.insert p (o.id :: writers.getD p [])
  writers := writers.toList.foldl (fun m (p, cs) => m.insert p cs.reverse) {}
  let keys := writers.toList.map (·.1) |>.toArray
  -- Clearing the largest-object cache preserves every op/snapshot read:
  -- opRd_uncached_eq and snapRd_uncached_eq. Per-key caches serve head reads.
  let opTable : OpTable := ⟨rows, order.toList, {}⟩
  return ⟨opTable, anc, deps, writers, (mainD lb).toArray, keys⟩

def eqOp (a b : Option COp) : Bool :=
  (a.map fun o => (o.id, lrawC.enc o.raw, o.chg, o.pos)) ==
    (b.map fun o => (o.id, lrawC.enc o.raw, o.chg, o.pos))

def eqRC : FRC → FRC → Bool
  | .tree a ha, .tree b hb =>
    (a.toList.map fun o => (o.id, trawC.enc o.raw, o.past)) ==
      (b.toList.map fun o => (o.id, trawC.enc o.raw, o.past)) &&
      ha.toList.mergeSort (· ≤ ·) == hb.toList.mergeSort (· ≤ ·)
  | .lines a, .lines b =>
    a.opsRev == b.opsRev && a.has.toList == b.has.toList && a.verts.toList == b.verts.toList &&
    a.edgesRev == b.edgesRev && a.inc.toList == b.inc.toList && a.dead.toList == b.dead.toList &&
    a.dels.toList == b.dels.toList
  | _, _ => false

def prepare (dir out : String) : IO UInt32 := do
  IO.FS.createDirAll out
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ix := ixL ob lb
  IO.FS.writeBinFile s!"{out}/index" (encIx ix)
  let om ← Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mmap.open s!"{out}/index"
  let T ← tables om xm lb
  let (kc, kb, wi, wc) := writersTabsF T.writers 4096
  IO.FS.writeBinFile s!"{out}/kc" (encTM tabMagic kc)
  IO.FS.writeBinFile s!"{out}/kb" kb.toByteArray
  IO.FS.writeBinFile s!"{out}/wi" (encIx wi)
  IO.FS.writeBinFile s!"{out}/wc" (encTM tabMagic wc)
  IO.println s!"prepared {ix.length} changes, {T.keys.size} keys"
  return 0

/-- No expanded state or whole decoded-object list is kept by this constructor. -/
@[noinline] def inputs (dir out : String) : IO (RdTables × Tables) := do
  let om ← Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mmap.open s!"{out}/index"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let small ← match bootScan ob lb with
    | .error e => throw (IO.userError e)
    | .ok s => pure s
  let locs := objLocs ob
  let T ← tables om xm lb
  let get := changeAtMS om xm
  let D : RdTables := {
    objects := om, index := xm
    keyCells := ← Mmap.open s!"{out}/kc"
    keyBytes := ← Mmap.open s!"{out}/kb"
    writerIndex := ← Mmap.open s!"{out}/wi"
    writerCells := ← Mmap.open s!"{out}/wc"
    buckets := 4096, base := small.storeOrder.size, small, locs
    owners := ownRowsScan get small.storeOrder.toList
    mono := monoTexts get small.storeOrder.toList }
  return (D,T)

@[noinline] def reader (D : RdTables) (T : Tables) : Rd :=
  let get := changeAtMS D.objects D.index
  let writers := fun p => T.writers.getD p []
  rdDisk D (opRd get T.ops) (ancRd get writers T.anc)
    (snapRd get writers T.main T.ops T.anc T.deps)

def absentHashes (locs : List (Cli.Hash × Nat × Nat)) : List Cli.Hash :=
  let present := hashSet locs
  ((List.range 2000).map fun n => List.replicate 30 0 ++ [UInt8.ofNat n,UInt8.ofNat (n / 256)]).filter (!present.contains ·) |>.take 1000

def footprint (dir out : String) (heads : Bool := false) : IO UInt32 := do
  let (D,T) ← inputs dir out
  let R := reader D T
  IO.println s!"resident metadata: {T.ops.order.length} changes, {T.keys.size} keys, mono text ids {D.mono}"
  (← IO.getStdout).flush
  let mut count := 0
  let mut bytes := 0
  for c in T.ops.order do
    let P := prepareDiskAt D R (some c)
    if let some o := P.obj c then
      count := count + 1
      if let some (x,_) := o.texts.head? then
        if (R.text x).isNone then throw (IO.userError s!"missing ordinary text {x}")
      for (x,_) in o.texts do
        if let some b := P.text x then bytes := bytes + b.size
    if count % 1000 == 0 then
      IO.println s!"resident object/text changes {count}/{T.ops.order.length}, peak {← peakKB} kB"
      (← IO.getStdout).flush
  IO.println s!"resident objects/texts done; peak {← peakKB} kB"
  (← IO.getStdout).flush
  let mut keys := 0
  for p in T.keys do
    bytes := bytes + (R.writers p).length
    if heads then
      match R.head p with
      | .tree a _ => bytes := bytes + a.size
      | .lines s => bytes := bytes + s.opsRev.length
    keys := keys + 1
    if heads && keys % 100 == 0 then
      IO.println s!"resident expanded heads {keys}/{T.keys.size}, peak {← peakKB} kB"
      (← IO.getStdout).flush
  for (h,_,_) in D.locs do if R.hasObj h then count := count + 1
  for h in absentHashes D.locs do if R.hasObj h then throw (IO.userError "absent hash found")
  let peak ← peakKB
  IO.println s!"resident checked {count} objects/hashes, checksum {bytes}, peak RSS {peak} kB"
  return if peak * 1024 < 1000000000 then 0 else 1

def compare (dir out : String) : IO UInt32 := do
  let (D,T) ← inputs dir out
  let R := reader D T
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let st ← match FState.loadB ob lb with
    | .error e => throw (IO.userError e)
    | .ok s => pure s
  IO.println s!"oracle loaded: {st.changes.size} changes, {st.texts.size} texts"
  (← IO.getStdout).flush
  let mut bad := 0
  if R.main != st.main || R.storeOrder != st.storeOrder || R.nextId != st.nextId ||
      R.nextChange != st.nextChange || R.headIs != st.headIs then bad := bad + 1
  if R.log.map (Record.codec Codec.bytes).enc != st.log.map (Record.codec Codec.bytes).enc then bad := bad + 1
  for (i,o) in st.changes.toList do
    match R.obj i with
    | none => bad := bad + 1
    | some a => if !eqB (cobjB.enc a ByteArray.empty) (cobjB.enc o ByteArray.empty) then bad := bad + 1
  for i in [st.nextChange:st.nextChange+1000] do
    if (R.obj i).isSome != st.changes[i]?.isSome then bad := bad + 1
  IO.println s!"objects checked, mismatches so far {bad}"
  match st.head.get [] with
  | .tree ops _ =>
    let cells := ops.foldl (fun n o => n + o.past.length) 0
    IO.println s!"root tree ops {ops.size}, stored past-id cells {cells}"
    (← IO.getStdout).flush
  | _ => pure ()
  let W := writersIx st
  let mut nkeys := 0
  let allKeys := (T.keys.toList ++ W.toList.map (·.1)).eraseDups.toArray
  for p in allKeys.push ["absent-footcheck-p1"] do
    if R.writers p != W.getD p [] then bad := bad + 1
    if !eqRC (R.head p) (st.head.get p) then
      if bad < 10 then IO.println s!"head mismatch {repr p}"
      bad := bad + 1
    nkeys := nkeys + 1
    if nkeys % 100 == 0 then
      IO.println s!"keys {nkeys}/{T.keys.size}"
      (← IO.getStdout).flush
  let mut texts := 0
  for c in T.ops.order do
    let P := prepareDiskAt D R (some c)
    let some o := P.obj c | throw (IO.userError s!"missing text owner {c}")
    if let some (x,_) := o.texts.head? then
      if R.text x != st.texts[x]? then bad := bad + 1
    for (x,_) in o.texts do
      if P.text x != st.texts[x]? then bad := bad + 1
      texts := texts + 1
    if c % 1000 == 0 then
      IO.println s!"text changes {c}/{T.ops.order.length}, texts {texts}"
      (← IO.getStdout).flush
  if texts != st.texts.size then bad := bad + 1
  for x in [st.nextId:st.nextId+1000] do
    if R.text x != st.texts[x]? then bad := bad + 1
  for (h,_) in st.objs.objs do
    if R.hasObj h != (st.objs.objs.lookup h).isSome then bad := bad + 1
  let absent := absentHashes D.locs
  if absent.length != 1000 then bad := bad + 1
  for h in absent do
    if R.hasObj h != (st.objs.objs.lookup h).isSome then bad := bad + 1
  IO.println s!"checked {st.changes.size} objects, {nkeys} keys, {st.texts.size} texts, {D.locs.length} stored + {absent.length} absent hashes"
  IO.println s!"comparison peak RSS {← peakKB} kB"
  IO.println s!"mismatches {bad}"
  return if bad == 0 then 0 else 1
end FootCheckP1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--prepare", dir, out] => FootCheckP1.prepare dir out
  | ["--footprint", dir, out] => FootCheckP1.footprint dir out
  | ["--query-memory", dir, out] => FootCheckP1.footprint dir out true
  | ["--compare", dir, out] => FootCheckP1.compare dir out
  | [dir, ws] =>
    unless ← System.FilePath.pathExists ws do throw (IO.userError s!"workspace missing: {ws}")
    let exe := (← IO.appPath).toString
    let tmp := (← IO.getEnv "TMPDIR").getD "/tmp"
    let out := s!"{tmp}/footcheck-p1-{← IO.monoNanosNow}"
    try
      for mode in ["--prepare", "--footprint", "--compare"] do
        let child ← IO.Process.spawn {cmd := exe, args := #[mode, dir, out]}
        let code ← child.wait
        if code != 0 then return code
      return 0
    finally
      for name in ["index", "kc", "kb", "wi", "wc"] do
        let path := s!"{out}/{name}"
        if ← System.FilePath.pathExists path then IO.FS.removeFile path
      if ← System.FilePath.pathExists out then IO.FS.removeDir out
  | _ => IO.eprintln "usage: footcheck_p1 STORE WORKSPACE"; return 2
