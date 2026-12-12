import Mochi.Foot.Derived
import Mochi.Disk.IxSearch

/-! Read-only differential check. Preparation, footprint measurement and the
loaded-state oracle run in separate processes, consecutively. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk Mochi.Foot

namespace FootCheckP2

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
  let mut largest : Option CObj := none
  let mut largestSize := 0
  for n in [0:xm.u64 8 / 3] do
    let i := cellM xm (3 * n)
    let some o := changeAtMS om xm i | throw (IO.userError s!"missing object {i}")
    order := order.push o.id
    if let some e := o.edits.head? then rows := rows.push (e.id, o.id)
    anc := ancStep anc o
    deps := deps.insert o.id o.deps
    for p in (o.edits.map (·.key)).eraseDups do
      writers := writers.insert p (o.id :: writers.getD p [])
    let sz := o.edits.length
    if largest.isNone || largestSize < sz then
      largest := some o
      largestSize := sz
  writers := writers.toList.foldl (fun m (p, cs) => m.insert p cs.reverse) {}
  let keys := writers.toList.map (·.1) |>.toArray
  let opTable : OpTable := ⟨rows, order.toList, opsIndex (largest.toList.flatMap objOps)⟩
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

def prepare (dir ixPath : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ix := ixL ob lb
  IO.FS.writeBinFile ixPath (encIx ix)
  IO.println s!"index rows {ix.length}"
  return 0

def keyMemory (om xm : Mmap) (T : Tables) (p : Path) : IO Unit := do
  let S := snapMapIndexed (changeAtMS om xm) (fun p => T.writers.getD p []) T.main T.ops T.anc T.deps p
  let mut n := 0
  for (_, s) in S.toList do n := n + s.ids.size
  IO.println s!"footprint key {repr p}: {S.size} snapshots, total ids {n}, peak RSS {← peakKB} kB"

def footprint (dir ixPath : String) : IO UInt32 := do
  let om ← Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mmap.open ixPath
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let T ← tables om xm lb
  let t0 ← IO.monoNanosNow
  let mut total := 0
  for i in T.ops.order do
    if let some a := ancRd (changeAtMS om xm) (fun p => T.writers.getD p []) T.anc i then
      total := total + a.size
  let t1 ← IO.monoNanosNow
  IO.println s!"footprint changes {T.ops.order.length}, keys {T.keys.size}, cached ops {T.ops.cache.size}"
  IO.println s!"ancestor reads {T.ops.order.length}, total ancestors {total}, ns per anc {(t1-t0) / max 1 T.ops.order.length}"
  let mut picked : Path := []
  let mut nw := 0
  for p in T.keys do
    if !p.isEmpty && nw < (T.writers.getD p []).length then
      picked := p
      nw := (T.writers.getD p []).length
  keyMemory om xm T picked
  keyMemory om xm T []
  IO.println s!"footprint peak RSS {← peakKB} kB"
  return 0

def compare (dir ixPath : String) : IO UInt32 := do
  let om ← Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mmap.open ixPath
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let T ← tables om xm lb
  IO.println s!"metadata ready: {T.ops.order.length} changes, {T.keys.size} keys"
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let started ← IO.monoMsNow
  let st ← match FState.loadB ob lb with
    | .error e => throw (IO.userError e)
    | .ok s => pure s
  IO.println s!"oracle loaded in {(← IO.monoMsNow) - started} ms"
  let mut bad := 0
  let mut nops := 0
  let mut nchanges := 0
  for c in T.ops.order do
    let some o := changeAtMS om xm c | throw (IO.userError s!"missing {c}")
    let get := fun i => if i == c then some o else changeAtMS om xm i
    let P := prepareOpTable get T.ops c
    let own := objOps o
    if let some co := own.head? then
      if !eqOp (opRd get T.ops co.id) st.env.ops[co.id]? then bad := bad + 1
    for co in own do
      if !eqOp (opRd get P co.id) st.env.ops[co.id]? then bad := bad + 1
      nops := nops + 1
    nchanges := nchanges + 1
    if nchanges % 1000 == 0 then IO.println s!"op changes {nchanges}/{T.ops.order.length}"
  if nops != st.env.ops.size then bad := bad + 1
  for x in [st.nextId:st.nextId+3] do
    if !eqOp (opRd (changeAtMS om xm) T.ops x) st.env.ops[x]? then bad := bad + 1
  IO.println s!"ops {nops}, mismatches so far {bad}"
  let t0 ← IO.monoNanosNow
  for c in T.ops.order do
    if (ancRd (changeAtMS om xm) (fun p => T.writers.getD p []) T.anc c).map (·.toList) !=
        st.env.anc[c]?.map (·.toList) then bad := bad + 1
  for c in [st.nextChange:st.nextChange+100] do
    if (ancRd (changeAtMS om xm) (fun p => T.writers.getD p []) T.anc c).map (·.toList) !=
        st.env.anc[c]?.map (·.toList) then bad := bad + 1
  let t1 ← IO.monoNanosNow
  IO.println s!"ancestors {T.ops.order.length}, compare ns per anc {(t1-t0) / max 1 T.ops.order.length}"
  let mut pairs : Std.HashMap Path (List Nat) := {}
  let mut mainSet : Std.HashSet Nat := {}
  for i in T.main do mainSet := mainSet.insert i
  for p in T.keys do
    pairs := pairs.insert p ((T.writers.getD p []).filter mainSet.contains)
  let mut seed : UInt64 := 0xc2754
  for _ in [0:2000] do
    seed := seed * 6364136223846793005 + 1442695040888963407
    let i := T.main[seed.toNat % T.main.size]!
    seed := seed * 6364136223846793005 + 1442695040888963407
    let p := T.keys[seed.toNat % T.keys.size]!
    pairs := pairs.insert p (i :: pairs.getD p [])
  pairs := pairs.insert ["absent-footcheck-p2"] (T.main.toList.take 3)
  let mut nsnaps := 0
  let mut nkeys := 0
  for (p, ids) in pairs.toList do
    if ids.isEmpty then continue
    -- P2 assumes the compact-object read equation. Share those input objects
    -- during the exhaustive sweep; the separate footprint process above
    -- supplies mapped reads and retains no loaded state.
    let S := snapMapIndexed (fun i => st.changes[i]?) (fun p => T.writers.getD p []) T.main T.ops T.anc T.deps p
    for i in ids do
      if !eqRC (S.getD i (FRC.empty p)) (st.snapAt i p) then
        if bad < 10 then IO.println s!"snapshot mismatch change {i}, key {repr p}"
        bad := bad + 1
      nsnaps := nsnaps + 1
    nkeys := nkeys + 1
    if nkeys % 100 == 0 then IO.println s!"snapshot keys {nkeys}/{pairs.size}"
  IO.println s!"snapshots {nsnaps} (all main writer pairs + 2000 random pairs + absent key), keys {nkeys}"
  IO.println s!"comparison peak RSS {← peakKB} kB"
  IO.println s!"mismatches {bad}"
  return if bad == 0 then 0 else 1

end FootCheckP2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--prepare", dir, ix] => FootCheckP2.prepare dir ix
  | ["--footprint", dir, ix] => FootCheckP2.footprint dir ix
  | ["--compare", dir, ix] => FootCheckP2.compare dir ix
  | [dir, ws] =>
    unless ← System.FilePath.pathExists ws do throw (IO.userError s!"workspace missing: {ws}")
    let exe := (← IO.appPath).toString
    let ix := s!"/tmp/footcheck-p2-{← IO.monoNanosNow}.idx"
    try
      for mode in ["--prepare", "--footprint", "--compare"] do
        let child ← IO.Process.spawn {cmd := exe, args := #[mode, dir, ix]}
        let code ← child.wait
        if code != 0 then return code
      return 0
    finally
      if ← System.FilePath.pathExists ix then IO.FS.removeFile ix
  | _ => IO.eprintln "usage: footcheck_p2 STORE WORKSPACE"; return 2
