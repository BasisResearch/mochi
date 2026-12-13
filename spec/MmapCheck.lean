import Mochi.Disk.IxFmt
import Mochi.Disk.ObjB
import Mochi.Disk.IxSearch
import Mochi.Disk.DepsTab
import Mochi.Disk.Reads
import Mochi.Disk.KeyTab
import Mochi.Disk.IxWrite
import Mochi.Disk.KeyWrite
import Mochi.Disk.Mirror
import Mochi.Disk.HeadAt
import Mochi.Disk.MirrorH
import Mochi.Disk.Guard
import Mochi.Disk.RTabBuild
import Mochi.Disk.RTab2Run
import Mochi.Disk.RTab2Read
import Mochi.Hot.ItemsC
import Mochi.Forge.SiteFl

/-!
`mmapcheck`: the mmap shim's differential test (test driver, not shipped).

* `mmapcheck files F...`: every accessor of the shim on each file against its
  Lean body over the file's bytes read with `readBinFile`: `size`, `u8` and
  `u64` at every offset up to 1 MiB and then a stride, the last 16 offsets and
  past the end (including a number that is not a machine word), and slices and
  in-place comparisons at random and edge positions.
* `mmapcheck random N DIR`: N random files (sizes 0..300, plus truncated and
  bit-flipped encoded tables), each checked as above.
* `mmapcheck store DIR`: writes the change index of the store `DIR/.mochi` as a
  table file, maps it and the objects file, and compares `changeAtM` for every
  change with the loaded state's change; prints time and peak RSS.
-/

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Disk

def peakKB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status" <|> pure ""
  for l in s.splitOn "\n" do
    if l.startsWith "VmHWM:" then
      return ((l.drop 6).trim.takeWhile Char.isDigit).toNat!
  return 0

structure Rng where s : UInt64
def Rng.next (r : Rng) : Rng × Nat :=
  let x := r.s ^^^ (r.s <<< 13); let x := x ^^^ (x >>> 7); let x := x ^^^ (x <<< 17)
  (⟨x⟩, x.toNat)

/-- Compare every accessor on one file; the number of mismatches. -/
def checkFile (path : String) (seed : UInt64) : IO Nat := do
  let B ← IO.FS.readBinFile path
  let m ← Mmap.open path
  let n := B.size
  let mut bad := 0
  if m.size != n then IO.println s!"{path}: size {m.size} != {n}"; bad := bad + 1
  let big := 2 ^ 70
  let mut offs : Array Nat := #[]
  for i in [0:min n (1 <<< 20) + 2] do offs := offs.push i
  if n > (1 <<< 20) then
    let mut i := 1 <<< 20
    while i < n do offs := offs.push i; i := i + 4093
  for k in [0:24] do offs := offs.push (n + 8 - k)
  offs := offs.push big
  offs := offs.push (2 ^ 63)
  offs := offs.push (2 ^ 64 - 1)
  for i in offs do
    if m.u8 i != B[i]?.getD 0 then bad := bad + 1
    if m.u64 i != rdU64 B i then bad := bad + 1
  let mut r : Rng := ⟨seed ||| 1⟩
  let lens : List Nat := [0, 1, 7, 8, 9, 100, n, n + 1, big, 2 ^ 64 - 1]
  for _ in [0:2000] do
    let (r1, a) := r.next; let (r2, b) := r1.next; r := r2
    let i := if a % 5 == 0 then n - min n (b % 16) else if a % 7 == 0 then big else a % (n + 10)
    let l := if b % 3 == 0 then lens[(b / 3) % lens.length]! else b % 300
    let sl := m.slice i l
    let sp := sliceRef B i l
    if sl.toList != sp.toList then bad := bad + 1
    if m.eqAt i l sp != true then bad := bad + 1
    -- a different array of the same length, and one of another length
    if sp.size > 0 then
      let q := sp.set! 0 (sp[0]! + 1)
      if m.eqAt i l q != false then bad := bad + 1
    if m.eqAt i l (sp.push 0) != false then bad := bad + 1
  if (m.model).toList != B.toList then bad := bad + 1
  return bad

def checkStore (dir : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ix := ixL ob lb
  let cs := ixCells ix
  IO.println s!"{ix.length} changes; cells fit: {cs.all (· < 256 ^ 8)}"
  let ixPath := s!"/tmp/mmapcheck-ix-{(← IO.monoNanosNow)}"
  IO.FS.writeBinFile ixPath (encT cs)
  match FState.loadB ob lb with
  | .error e => IO.println s!"load error {e}"; return 1
  | .ok st =>
    let om ← Mmap.open s!"{dir}/.mochi/objects"
    let xm ← Mmap.open ixPath
    let mut bad := 0
    for i in st.storeOrder do
      if (changeAtM om xm i).map cobjC.enc != st.changes[i]?.map cobjC.enc then bad := bad + 1
      if (changeAtMB om xm i).map cobjC.enc != st.changes[i]?.map cobjC.enc then bad := bad + 1
    -- the same through the sorted-magic file and binary search
    let ixPathS := ixPath ++ ".s"
    IO.FS.writeBinFile ixPathS (encIx ix)
    let xs ← Mmap.open ixPathS
    IO.println s!"index magic sorted: {xs.u64 0 == tabMagicS}"
    for i in st.storeOrder do
      if (changeAtMS om xs i).map cobjC.enc != st.changes[i]?.map cobjC.enc then bad := bad + 1
    for i in [0:3] do
      if (changeAtMS om xs i).isSome != st.changes[i]?.isSome then bad := bad + 1
    for i in [st.nextChange : st.nextChange + 50] do
      if (changeAtMS om xs i).isSome then bad := bad + 1
    IO.FS.removeFile ixPathS
    -- ids not in the store
    for i in [st.nextChange : st.nextChange + 50] do
      if (changeAtM om xm i).isSome then bad := bad + 1
    IO.println s!"changeAtM vs the loaded state: {bad} differ of {st.storeOrder.size}"
    IO.FS.removeFile ixPath
    return if bad == 0 then 0 else 1

/-- Only the mapped reads, in a fresh process: time and memory per read. -/
def timeStore (dir : String) (ixPath : String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let om ← Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mmap.open ixPath
  let t1 ← IO.monoNanosNow
  let rows := xm.u64 8 / 3
  let last := cellM xm (3 * (rows - 1))
  let first := cellM xm 0
  IO.println s!"{rows} changes, first id {first}, last id {last}"
  let t2 ← IO.monoNanosNow
  let a := changeAtM om xm last
  IO.println s!"last change found: {a.isSome}"
  let t3 ← IO.monoNanosNow
  let b := changeAtM om xm first
  IO.println s!"first change found: {b.isSome}"
  let t4 ← IO.monoNanosNow
  let mut n := 0
  for k in [0:200] do
    let i := cellM xm (3 * (rows - 1 - k))
    if (changeAtM om xm i).isSome then n := n + 1
  IO.println s!"200 more found: {n}"
  let t5 ← IO.monoNanosNow
  let bB := changeAtMB om xm first
  IO.println s!"first change (bytes decoder) found: {bB.isSome}"
  let t6 ← IO.monoNanosNow
  let mut nB := 0
  for k in [0:200] do
    let i := cellM xm (3 * (rows - 1 - k))
    if (changeAtMB om xm i).isSome then nB := nB + 1
  IO.println s!"200 more (bytes decoder) found: {nB}"
  let t7 ← IO.monoNanosNow
  IO.println s!"bytes decoder: first change {(t6 - t5) / 1000} us; 200 recent changes {(t7 - t6) / 1000} us; peak RSS {← peakKB} kB"
  IO.println s!"open both {(t1 - t0) / 1000} us; last change (full scan) {(t3 - t2) / 1000} us; first change {(t4 - t3) / 1000} us; 200 recent changes {(t5 - t4) / 1000} us; peak RSS {← peakKB} kB"
  return 0

/-- Only the bytes decoder, in a fresh process. -/
def timeStoreB (dir : String) (ixPath : String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let om ← Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mmap.open ixPath
  let t1 ← IO.monoNanosNow
  let rows := xm.u64 8 / 3
  let first := cellM xm 0
  let last := cellM xm (3 * (rows - 1))
  IO.println s!"{rows} changes"
  let t2 ← IO.monoNanosNow
  let a := changeAtMS om xm last
  IO.println s!"last found {a.isSome}"
  let t3 ← IO.monoNanosNow
  let b := changeAtMS om xm first
  IO.println s!"first found {b.isSome}"
  let t4 ← IO.monoNanosNow
  let mut n := 0
  for k in [0:200] do
    if (changeAtMS om xm (cellM xm (3 * (rows - 1 - k)))).isSome then n := n + 1
  IO.println s!"200 found {n}"
  let t5 ← IO.monoNanosNow
  IO.println s!"bytes only: open {(t1 - t0) / 1000} us; last change (full scan + decode) {(t3 - t2) / 1000} us; first change {(t4 - t3) / 1000} us; 200 recent {(t5 - t4) / 1000} us; peak RSS {← peakKB} kB"
  return 0

/-- Random indexes (sorted, unsorted, with repeated ids): `lookupM` vs `find?`. -/
def searchCheck (N : Nat) (dir : String) : IO UInt32 := do
  let mut r : Rng := ⟨0x9E3779B97F4A7C15⟩
  let mut bad := 0
  let mut sorted := 0
  for k in [0:N] do
    let (r1, a) := r.next; let (r2, b) := r1.next; r := r2
    let n := a % 60
    let ix : List (Nat × Nat × Nat) := (List.range n).map fun j =>
      let id := match k % 3 with
        | 0 => j * (1 + b % 5) + b % 7          -- strictly increasing
        | 1 => (b * (j + 3)) % 97               -- unordered
        | _ => j / 2                            -- repeated ids
      (id, (a + j) % 1000, (b + j * j) % 1000)
    if strictIdsB ix then sorted := sorted + 1
    let p := s!"{dir}/s{k}"
    IO.FS.writeBinFile p (encIx ix)
    let xm ← Mmap.open p
    for i in [0:130] do
      if lookupM xm i != (ix.find? (·.1 == i)).map (·.2) then bad := bad + 1
    IO.FS.removeFile p
  IO.println s!"search: {N} indexes ({sorted} sorted), {bad} mismatches"
  return if bad == 0 then 0 else 1

def depsRandom (N : Nat) (dir : String) : IO UInt32 := do
  let mut r : Rng := ⟨0xD1B54A32D192ED03⟩
  let mut bad := 0
  for k in [0:N] do
    let (r1, a) := r.next; let (r2, b) := r1.next; r := r2
    let n := a % 40
    let L : List (Nat × List Nat) := (List.range n).map fun j =>
      let id := if k % 2 == 0 then j + 1 else (b * (j + 5)) % 23
      (id, (List.range ((a / (j + 1)) % 6)).map fun q => (b + q * j) % 50)
    let pd := s!"{dir}/d{k}"; let pe := s!"{dir}/e{k}"
    IO.FS.writeBinFile pd (encIx (spanRows 0 L))
    IO.FS.writeBinFile pe (encTM tabMagic (flatDeps L))
    let dx ← Mmap.open pd; let ex ← Mmap.open pe
    for i in [0:30] do
      if depsAtM dx ex i != ((L.find? (·.1 == i)).map (·.2)).getD [] then bad := bad + 1
    IO.FS.removeFile pd; IO.FS.removeFile pe
  IO.println s!"deps: {N} random tables, {bad} mismatches"
  return if bad == 0 then 0 else 1

def depsStore (dir out : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ix := ixL ob lb
  let L := depsList ob ix
  IO.FS.writeBinFile s!"{out}.ixs" (encIx ix)
  IO.FS.writeBinFile s!"{out}.span" (encIx (spanRows 0 L))
  IO.FS.writeBinFile s!"{out}.deps" (encTM tabMagic (flatDeps L))
  IO.println s!"tables written: {L.length} changes, {(flatDeps L).length} dependency ids, span sorted {strictIdsB (spanRows 0 L)}"
  match FState.loadB ob lb with
  | .error e => IO.println s!"load error {e}"; return 1
  | .ok st =>
    let xm ← Mmap.open s!"{out}.ixs"
    let dx ← Mmap.open s!"{out}.span"; let ex ← Mmap.open s!"{out}.deps"
    let mut bad := 0
    for i in st.storeOrder do
      if depsAtM dx ex i != Agent.depsOf st i then bad := bad + 1
    if orderM xm != st.storeOrder.toList then bad := bad + 1
    let ord := st.storeOrder.toList
    for a in [ord.getLast?.getD 0, ord[ord.length / 2]?.getD 0, ord[0]?.getD 0, 999999] do
      let p1 := Agent.pastOf (depsAtM dx ex) (orderM xm) a
      let p2 := Agent.pastOf (Agent.depsOf st) ord a
      if p1.size != p2.size || p1.toList.any (!p2.contains ·) then bad := bad + 1
    IO.println s!"deps and pasts through the mapped tables vs the loaded state: {bad} differ ({st.storeOrder.size} changes)"
    return if bad == 0 then 0 else 1

def pastTime (out : String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let xm ← Mmap.open s!"{out}.ixs"
  let dx ← Mmap.open s!"{out}.span"; let ex ← Mmap.open s!"{out}.deps"
  let ord := orderM xm
  IO.println s!"{ord.length} changes"
  let t1 ← IO.monoNanosNow
  let a := ord.getLast?.getD 0
  let p := Agent.pastOf (depsAtM dx ex) ord a
  IO.println s!"past of the last change: {p.size}"
  let t2 ← IO.monoNanosNow
  let d := depsAtM dx ex a
  IO.println s!"its deps {d}"
  let t3 ← IO.monoNanosNow
  IO.println s!"open + order {(t1 - t0) / 1000} us; one change's deps {(t3 - t2) / 1000} us; past of the last change {(t2 - t1) / 1000} us; peak RSS {← peakKB} kB"
  return 0

/-- Write the four writer tables of `W` with `B` buckets to `out.{kc,kb,ws,wc}`;
whether every cell fits a u64. -/
def writeKeyTabs (W : Std.HashMap Path (List ChangeId)) (B : Nat) (out : String) : IO Bool := do
  let (kc, kbl, sp, wc) := writersTabsF W B
  IO.FS.writeBinFile s!"{out}.kc" (encTM tabMagic kc)
  IO.FS.writeBinFile s!"{out}.kb" kbl.toByteArray
  IO.FS.writeBinFile s!"{out}.ws" (encIx sp)
  IO.FS.writeBinFile s!"{out}.wc" (encTM tabMagic wc)
  let fit := fun (l : List Nat) => l.all (· < 2 ^ 64)
  return fit kc && fit (ixCells sp) && fit wc

def openKeyTabs (out : String) : IO (Mmap × Mmap × Mmap × Mmap) := do
  return (← Mmap.open s!"{out}.kc", ← Mmap.open s!"{out}.kb", ← Mmap.open s!"{out}.ws", ← Mmap.open s!"{out}.wc")

def keysRandom (N : Nat) (dir : String) : IO UInt32 := do
  let mut r : Rng := ⟨0x9E3779B97F4A7C15⟩
  let mut bad := 0
  let mut found := 0
  for k in [0:N] do
    let (r1, a) := r.next; let (r2, b) := r1.next; r := r2
    let n := a % 30
    let names := ["a", "b", "src", "Ünï", "", "x.lean", "coord"]
    let path := fun (j : Nat) => (List.range (j % 3 + (if j % 7 == 0 then 0 else 1))).map fun q => names[(j * 5 + q * b) % names.length]!
    let W : Std.HashMap Path (List ChangeId) := (List.range n).foldl (fun m j =>
      m.insert (path (j + b)) ((List.range ((a / (j + 1)) % 5)).map fun q => (b + q * j) % 1000)) {}
    let B := 1 + (b % 4) * (if k % 3 == 0 then 0 else n)
    let out := s!"{dir}/k{k}"
    if !(← writeKeyTabs W B out) then bad := bad + 1
    let (cm, kb, dx, ex) ← openKeyTabs out
    for j in [0:60] do
      let p := path (j + b)
      if writersM cm kb dx ex p != W.getD p [] then bad := bad + 1
      if W.contains p then found := found + 1
    for e in ["kc", "kb", "ws", "wc"] do IO.FS.removeFile s!"{out}.{e}"
  IO.println s!"keys: {N} random writer maps, {found} present lookups, {bad} mismatches"
  return if bad == 0 then 0 else 1

def keysStore (dir out : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  match FState.loadB ob lb with
  | .error e => IO.println s!"load error {e}"; return 1
  | .ok st =>
    let W := writersD ob (ixL ob lb)
    let B := max 1 W.size
    let ok ← writeKeyTabs W B out
    let (cm, kb, dx, ex) ← openKeyTabs out
    let Ws := Agent.writersIx st
    let mut bad := if ok then 0 else 1
    for (p, ws) in Ws.toList do
      if writersM cm kb dx ex p != ws then bad := bad + 1
    for p in [["no", "such", "path"], [], ["spec"]] do
      if writersM cm kb dx ex p != Ws.getD p [] then bad := bad + 1
    IO.println s!"writers through the mapped key tables vs the loaded state: {bad} differ ({Ws.size} keys, {B} buckets)"
    return if bad == 0 then 0 else 1

def keysTime (out : String) (path : String) : IO UInt32 := do
  let p : Path := path.splitOn "/"
  let t0 ← IO.monoNanosNow
  let (cm, kb, dx, ex) ← openKeyTabs out
  let t1 ← IO.monoNanosNow
  let ws := writersM cm kb dx ex p
  IO.println s!"{path}: {ws.length} writers, last {ws.getLast?}"
  let t2 ← IO.monoNanosNow
  IO.println s!"open {(t1 - t0) / 1000} us; writers of one path {(t2 - t1) / 1000} us; peak RSS {← peakKB} kB"
  return 0

/-- Memory of this process: peak, resident, anonymous and file-backed resident (kB). -/
def memLine : IO String := do
  let s ← IO.FS.readFile "/proc/self/status" <|> pure ""
  let get := fun (k : String) => Id.run do
    for l in s.splitOn "\n" do
      if l.startsWith k then return ((l.drop k.length).trim.takeWhile Char.isDigit).toString
    return "?"
  return s!"peak {get "VmHWM:"} rss {get "VmRSS:"} anon {get "RssAnon:"} file {get "RssFile:"} kB"

/-- One change shown, with memory after each stage. -/
def showMem (dir ixPath : String) (which : String) : IO UInt32 := do
  IO.println s!"start: {← memLine}"
  let om ← Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mmap.open ixPath
  IO.println s!"opened: {← memLine}"
  let rows := xm.u64 8 / 3
  let i := if which == "first" then cellM xm 0 else cellM xm (3 * (rows - 1))
  match lookupM xm i with
  | none => IO.println "not found"; return 1
  | some (off, len) =>
    IO.println s!"change {i}: payload {len} bytes at {off}; looked up: {← memLine}"
    let sl := om.slice off len
    IO.println s!"sliced {sl.size}: {← memLine}"
    match decodeB cobjB sl with
    | none => IO.println "undecodable"; return 1
    | some o =>
      IO.println s!"decoded ({o.deps.length} deps): {← memLine}"
      return 0

/-- A crash during a landing: each table cut at a random byte within what that
landing appended (from `before`), its count bytes scrambled (`PInv`: a prefix of
the right bytes, any count). -/
def crashTabs (t : IxTabs) (before : List Nat) (r : Rng) : IO Rng := do
  let mut r := r
  for (p, lo) in [t.ix, t.span, t.deps].zip before do
    let b ← IO.FS.readBinFile p
    let (r1, a) := r.next; let (r2, c) := r1.next; r := r2
    let keep := lo + a % (b.size - lo + 1)
    let _ ← truncatePath p keep.toUInt64
    let _ ← writePath p ((b.extract 0 8) ++ (u64s c).toByteArray) 0
  return r

/-- Simulated landings on a store's tables, with crashes and recoveries between them. -/
def writerTest (dir out : String) (seed : Nat) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ix := ixL ob lb
  let L := depsList ob ix
  let mut r : Rng := ⟨(seed.toUInt64 + 1) * 0x9E3779B97F4A7C15⟩
  for _ in [0:8] do r := r.next.1
  let (r1, a) := r.next; r := r1
  -- start somewhere in the last 600 changes (Cove) or anywhere (smaller stores)
  let span := min ix.length 600
  let cut0 := ix.length - a % (span + 1)
  let some t0 ← buildTabs out (ix.take cut0) (L.take cut0) | IO.println "build failed"; return 1
  let mut t := t0
  let mut landings := 0
  let mut crashes := 0
  let mut rebuilds := 0
  let t0n ← IO.monoNanosNow
  while t.rows < ix.length do
    let (r2, b) := r.next; r := r2
    if b % 5 == 0 then
      let before ← [t.ix, t.span, t.deps].mapM fun (p : String) => do return (← IO.FS.readBinFile p).size
      let k := 1 + (b / 7) % 6
      if let some t' ← extendTabs t ((ix.drop t.rows).take k) ((L.drop t.rows).take k) then t := t'
      r ← crashTabs t before r
      crashes := crashes + 1
      match ← recoverTabs out with
      | some t' => t := t'
      | none =>
        rebuilds := rebuilds + 1
        let some t' ← buildTabs out (ix.take t.rows) (L.take t.rows) | return 1
        t := t'
    else
      let k := 1 + (b / 7) % 6
      let nix := (ix.drop t.rows).take k
      let nL := (L.drop t.rows).take k
      match ← extendTabs t nix nL with
      | some t' => t := t'; landings := landings + 1
      | none =>
        rebuilds := rebuilds + 1
        let some t' ← buildTabs out (ix.take (t.rows + nix.length)) (L.take (t.rows + nix.length)) | return 1
        t := t'
  let t1n ← IO.monoNanosNow
  let ok1 := (← IO.FS.readBinFile t.ix) == encIx ix
  let ok2 := (← IO.FS.readBinFile t.span) == encIx (spanRows 0 L)
  let ok3 := (← IO.FS.readBinFile t.deps) == encTM tabMagic (flatDeps L)
  let xm ← Mmap.open t.ix; let om ← Mmap.open s!"{dir}/.mochi/objects"
  let dx ← Mmap.open t.span; let ex ← Mmap.open t.deps
  let mut bad := 0
  match FState.loadB ob lb with
  | .error _ => bad := bad + 1
  | .ok st =>
    for i in st.storeOrder.toList.take 300 ++ st.storeOrder.toList.reverse.take 300 do
      if (changeAtMS om xm i).map (·.id) != st.changes[i]?.map (·.id) then bad := bad + 1
      if depsAtM dx ex i != Agent.depsOf st i then bad := bad + 1
  IO.println s!"writer: start {cut0}/{ix.length} changes, {landings} landings, {crashes} crashes recovered, {rebuilds} rebuilds; files = rebuilt tables: {ok1} {ok2} {ok3}; 600 reads vs loaded state: {bad} differ; {(t1n - t0n) / 1000000} ms"
  return if ok1 && ok2 && ok3 && bad == 0 then 0 else 1

/-- Landings over the writer tables' base + delta, rebasing every `K`, with
crashes during rebases (a next base half written, its pointer not moved). -/
def keyLsmTest (dir out : String) (K seed : Nat) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ix := ixL ob lb
  let ids := orderD ix
  IO.FS.writeBinFile s!"{out}.ix" (encIx ix)
  let om ← Mmap.open s!"{dir}/.mochi/objects"; let xm ← Mmap.open s!"{out}.ix"
  let mut r : Rng := ⟨(seed.toUInt64 + 1) * 0x9E3779B97F4A7C15⟩
  for _ in [0:8] do r := r.next.1
  let (r1, a) := r.next; r := r1
  let b0 := ids.length - a % (min ids.length 600 + 1)
  IO.FS.createDirAll out
  if !(← writeBase out (baseW ob ix b0) b0) then IO.println "base failed"; return 1
  let mut pos := b0
  let mut rebases := 0
  let mut crashes := 0
  let mut lastRebase := b0
  while pos < ids.length do
    let (r2, x) := r.next; r := r2
    pos := min ids.length (pos + 1 + x % 6)
    if pos - lastRebase ≥ K || pos == ids.length then
      let some base ← openBase out | IO.println "open failed"; return 1
      let delta := (ids.drop base.b).take (pos - base.b)
      if x % 4 == 0 then
        -- crash mid-rebase: next base's files partly written, pointer unchanged
        let d := s!"{out}/keys.{pos}"
        IO.FS.createDirAll d
        IO.FS.writeBinFile s!"{d}/kc" (ByteArray.mk #[1, 2, 3])
        crashes := crashes + 1
      else
        if !(← rebase out base om xm delta) then IO.println "rebase failed"; return 1
        rebases := rebases + 1
        lastRebase := pos
  let some base ← openBase out | return 1
  let delta := ids.drop base.b
  let mut bad := 0
  match FState.loadB ob lb with
  | .error _ => bad := 1
  | .ok st =>
    let Ws := Agent.writersIx st
    for (p, ws) in Ws.toList do
      if writersLsm base.cm base.kb base.dx base.ex om xm delta p != ws then
        bad := bad + 1; IO.println s!"differs: {p}"
    for p in [["no", "such"], []] do
      if writersLsm base.cm base.kb base.dx base.ex om xm delta p != Ws.getD p [] then
        bad := bad + 1; IO.println s!"absent differs: {p}"
    -- the base files are those written from scratch for the same changes
    let (kc, kbl, sp, wc) := writersTabsF (baseW ob ix base.b) (max 1 (baseW ob ix base.b).size)
    let d := s!"{out}/keys.{base.b}"
    if (← IO.FS.readBinFile s!"{d}/kc") != encTM tabMagic kc || (← IO.FS.readBinFile s!"{d}/kb") != kbl.toByteArray ||
       (← IO.FS.readBinFile s!"{d}/ws") != encIx sp || (← IO.FS.readBinFile s!"{d}/wc") != encTM tabMagic wc then
      IO.println "base files differ from the rebuilt ones"; bad := bad + 1
    IO.println s!"keylsm: start {b0}/{ids.length}, {rebases} rebases, {crashes} crashed rebases, base {base.b} + delta {delta.length}; {Ws.size} keys' writers vs loaded state: {bad} differ"
  return if bad == 0 then 0 else 1

/-- Time one key's writers through base + delta. -/
def keyLsmTime (dir out : String) (p : String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let some base ← openBase out | return 1
  let om ← Mmap.open s!"{dir}/.mochi/objects"; let xm ← Mmap.open s!"{out}.ix"
  let delta := (orderM xm).drop base.b
  let t1 ← IO.monoNanosNow
  let ws := writersLsm base.cm base.kb base.dx base.ex om xm delta (p.splitOn "/")
  IO.println s!"{p}: {ws.length} writers (delta {delta.length})"
  let t2 ← IO.monoNanosNow
  IO.println s!"open {(t1 - t0) / 1000} us; writers {(t2 - t1) / 1000} us; {← memLine}"
  return 0

/-- The mirror sync over a store file: the server's committed size grows by
random steps, the copy syncs (through the mapped reply), sometimes its tail is
damaged (the check must refuse; the copy is fetched whole), and random damage to
replies must never make the check pass with a wrong length. -/
def mirrorTest (file out : String) (seed : Nat) : IO UInt32 := do
  let srv ← IO.FS.readBinFile file
  let m ← Mmap.open file
  let mut r : Rng := ⟨(seed.toUInt64 + 1) * 0x9E3779B97F4A7C15⟩
  for _ in [0:8] do r := r.next.1
  let mut loc : ByteArray := .empty
  let mut lim := 0
  let mut syncs := 0
  let mut refused := 0
  let mut bad := 0
  let mut fuzzPass := 0
  while lim < srv.size do
    let (r1, x) := r.next; r := r1
    lim := min srv.size (lim + 1 + x % (srv.size / 40 + 2))
    let n := loc.size
    let rep := syncReplyM m lim n
    if rep != syncReply (srv.extract 0 lim) n then bad := bad + 1
    let (r2, y) := r.next; r := r2
    let mut cur := loc
    if y % 7 == 0 && n > 0 then
      -- damage the copy's tail
      let i := n - 1 - (y / 7) % (min n tailN)
      cur := cur.set! i (cur.get! i + 1)
    match syncTake n (tailOf cur n) rep with
    | some suf =>
      if cur != loc then bad := bad + 1  -- a damaged copy must be refused
      loc := loc ++ suf; syncs := syncs + 1
    | none =>
      if cur == loc then bad := bad + 1
      refused := refused + 1
      loc := srv.extract 0 lim  -- fetched whole
    if loc != srv.extract 0 lim then bad := bad + 1
    -- damage a reply at random: if the check still passes, the length must be the announced one
    for _ in [0:4] do
      let (r3, z) := r.next; r := r3
      if rep.size > 0 then
        let i := z % rep.size
        let rep2 := rep.set! i (rep.get! i ^^^ (1 + ((z / 4294967296) % 255).toUInt8))
        match syncTake n (tailOf loc n) rep2 with
        | some s2 => fuzzPass := fuzzPass + 1; if s2.size != rdU64 rep2 0 - n then bad := bad + 1
        | none => pure ()
  IO.println s!"mirror {file}: {srv.size} bytes, {syncs} syncs, {refused} refused (damaged copy, fetched whole), {fuzzPass} damaged replies passed (suffix bytes only); copy = server: {loc == srv}; {bad} bad"
  let _ := out
  return if bad == 0 && loc == srv then 0 else 1

/-- Compare `headFold` with the loaded head at every key (op ids, in order). -/
def headFoldTest (dir : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  match FState.loadB ob lb with
  | .error e => IO.println s!"load failed: {e}"; return 1
  | .ok st =>
    let t0 ← IO.monoMsNow
    let mut bad := 0
    let mut n := 0
    let keys := st.head.toList.map (·.1)
    for p in keys ++ [["no", "such"]] do
      n := n + 1
      let a := (st.head.get p).ids
      let b := (headFold st p).ids
      let ta := match st.head.get p with | .tree _ h => h.size | _ => 0
      let tb := match headFold st p with | .tree _ h => h.size | _ => 0
      if a != b || ta != tb then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"differs at {p}: {a.size} vs {b.size} ops"
    IO.println s!"headfold {dir}: {n} keys ({st.main.size} landed), {bad} differ; {(← IO.monoMsNow) - t0} ms"
    return if bad == 0 then 0 else 1

/-- The checked sync: as `mirror`, with hashes. Every damaged reply must be
refused; damage to the copy's bytes after its last whole chunk must be refused. -/
def mirrorHTest (file : String) (seed : Nat) : IO UInt32 := do
  let srv ← IO.FS.readBinFile file
  let m ← Mmap.open file
  let mut r : Rng := ⟨(seed.toUInt64 + 1) * 0x9E3779B97F4A7C15⟩
  for _ in [0:8] do r := r.next.1
  let z : HState := ⟨0, zero32⟩
  let mut loc : ByteArray := .empty
  let mut hc : HState := z
  let mut hsv : HState := z
  let mut lim := 0
  let (syncs, refusedCopy, refusedRep, bad) := (0, 0, 0, 0)
  let mut syncs := syncs
  let mut refusedCopy := refusedCopy
  let mut refusedRep := refusedRep
  let mut bad := bad
  let mut hashMs := 0
  while lim < srv.size do
    let (r1, x) := r.next; r := r1
    lim := min srv.size (lim + 1 + x % (srv.size / 40 + 2))
    let n := loc.size
    let t0 ← IO.monoMsNow
    let (rep, hsv2) := syncReplyHM m lim n hsv
    hashMs := hashMs + ((← IO.monoMsNow) - t0)
    hsv := hsv2
    if rep != syncReplyH (srv.extract 0 lim) n then bad := bad + 1
    let own := loc.extract (CH * hc.k) loc.size
    -- damaged replies: all refused
    for _ in [0:3] do
      let (r3, w) := r.next; r := r3
      let i := w % rep.size
      let rep2 := rep.set! i (rep.get! i ^^^ (1 + ((w / 4294967296) % 255).toUInt8))
      if (syncTakeH n (tailOf loc n) hc own rep2).isSome then bad := bad + 1 else refusedRep := refusedRep + 1
    -- a damaged copy (after its last whole chunk): refused
    let (r2, y) := r.next; r := r2
    if y % 5 == 0 && own.size > 0 then
      let j := (y / 5) % own.size
      let own2 := own.set! j (own.get! j + 1)
      if (syncTakeH n (tailOf loc n) hc own2 rep).isSome then bad := bad + 1 else refusedCopy := refusedCopy + 1
    match syncTakeH n (tailOf loc n) hc own rep with
    | some (suf, h') => loc := loc ++ suf; hc := h'; syncs := syncs + 1
    | none => bad := bad + 1; loc := srv.extract 0 lim; hc := (resume z loc).2
    if loc != srv.extract 0 lim then bad := bad + 1
  let fhOk := (resume z srv).1 == fileHash srv
  IO.println s!"mirrorh {file}: {srv.size} bytes, {syncs} syncs; {refusedRep} damaged replies refused, {refusedCopy} damaged copies refused; copy = server: {loc == srv}; resumed hash = whole-file hash: {fhOk}; server hashing {hashMs} ms in all; {bad} bad"
  return if bad == 0 && loc == srv && fhOk then 0 else 1

/-- The guarded Lean reads in `mread dump`'s form (C27-T-K's differential
test): on a damaged table, what was printed so far, then `DAMAGED`. -/
def dumpReads (dir : String) : IO UInt32 := do
  let xm ← Mmap.open s!"{dir}/changes"; let dx ← Mmap.open s!"{dir}/spans"; let ex ← Mmap.open s!"{dir}/deps"
  let out ← IO.getStdout
  let some ids := orderMG xm | out.putStrLn "DAMAGED"; return 0
  for id in ids do
    out.putStr s!"{id}"
    let some l := lookupMG xm id | out.putStrLn "DAMAGED"; return 0
    out.putStr (match l with | some (a, b) => s!" {a} {b}: " | none => " none: ")
    let some ds := depsAtMG dx ex id | out.putStrLn "DAMAGED"; return 0
    out.putStrLn (" ".intercalate (ds.map toString))
  return 0

/-- Build the rendered tables of a store (offline, as the mirror will). -/
def rtabsOf (dir out : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  match FState.loadB ob lb with
  | .error e => IO.println s!"load failed: {e}"; return 1
  | .ok st =>
    let t0 ← IO.monoMsNow
    let ok ← writeRTabs out st
    IO.println s!"rtabs {dir}: {ok}; {(← IO.monoMsNow) - t0} ms"
    return if ok then 0 else 1

/-- Op statistics of a store through its mapped tables (C27-T-M2 sizing). -/
def opStats (obj tabs : String) : IO UInt32 := do
  let om ← Mmap.open obj; let xm ← Mmap.open s!"{tabs}/changes"
  let mut ins := 0; let mut dels := 0; let mut tree := 0; let mut tb := 0; let mut nt := 0
  let mut lastMax := 0; let mut mono := true; let mut chg := 0
  for i in orderM xm do
    match changeAtMS om xm i with
    | none => pure ()
    | some o =>
      chg := chg + 1
      let mut mx := 0
      for e in o.edits do
        mx := max mx e.id
        match e with
        | .tree .. => tree := tree + 1
        | .line _ _ _ (.ins _ _) => ins := ins + 1
        | .line _ _ _ (.del _) => dels := dels + 1
      for (_, b) in o.texts do
        nt := nt + 1; tb := tb + b.size
      if o.edits.length > 0 then
        if (o.edits.map (·.id)).any (· ≤ lastMax) && lastMax > 0 then mono := false
        lastMax := max lastMax mx
  IO.println s!"changes {chg}; line ins {ins}, line del {dels}, tree ops {tree}; texts {nt}, {tb} bytes; op ids increase in store order: {mono}"
  return 0

/-- C27-T-M2: every text span of every change equals the decoded text. -/
def spanCheck (obj tabs : String) : IO UInt32 := do
  let om ← Mmap.open obj; let xm ← Mmap.open s!"{tabs}/changes"
  let mut n := 0; let mut bad := 0
  for i in orderM xm do
    let some (p, k) := lookupM xm i | bad := bad + 1
    let some o := changeAtMS om xm i | bad := bad + 1
    let arr := om.slice p k
    match R2.textSpans arr with
    | none => bad := bad + 1
    | some sp =>
      if sp.length != o.texts.length then bad := bad + 1
      for ((x, off, len), (y, b)) in sp.zip o.texts do
        n := n + 1
        if x != y || om.slice (p + off) len != b then bad := bad + 1
  IO.println s!"text spans: {n} compared, {bad} differ"
  return if bad == 0 then 0 else 1

/-- C27-T-M2 disk: what the objects hold (texts vs the rest), and how much of the
text is distinct. `out`: the distinct texts, one per line, for compression tests. -/
def textStats (obj tabs out : String) : IO UInt32 := do
  let om ← Mmap.open obj; let xm ← Mmap.open s!"{tabs}/changes"
  let mut n := 0; let mut tb := 0; let mut ob := 0
  let mut seen : Std.HashSet UInt64 := {}
  let mut ub := 0; let mut un := 0
  let h ← IO.FS.Handle.mk out .write
  for i in orderM xm do
    let some (p, k) := lookupM xm i | continue
    ob := ob + k
    let some sp := R2.textSpans (om.slice p k) | continue
    for (_, off, len) in sp do
      n := n + 1; tb := tb + len
      let b := om.slice (p + off) len
      let hv := hash b
      if !seen.contains hv then
        seen := seen.insert hv; ub := ub + len; un := un + 1
        h.write b; h.write "\n".toUTF8
  IO.println s!"objects (payloads) {ob} bytes; texts {n}, {tb} bytes; distinct texts {un}, {ub} bytes (64-bit hash)"
  return 0

/-- C27-T-M2: the Lean reads (`R2.Read`) of a list of commands (`CMD<TAB>ARG` per
line), each one's output to `out/K.out` and its exit code and message to `out/K.err`. -/
def r2Read (dir cmds out : String) : IO UInt32 := do
  let rd (n : String) : IO ByteArray := do
    try IO.FS.readBinFile s!"{dir}/r/{n}" catch _ => return .empty
  let t : R2.Read.T := ⟨← IO.FS.readBinFile s!"{dir}/objects", ← rd "lines", ← rd "ekeys", ← rd "big",
    ← rd "chg", ← rd "pairs", ← rd "ed", ← rd "el", ← rd "fl", ← rd "hk", ← rd "files", ← rd "fpaths",
    ← rd "fino"⟩
  IO.FS.createDirAll out
  let ls ← IO.FS.lines cmds
  for (l, k) in ls.toList.zipIdx do
    let (c, a) := match l.splitOn "\t" with | [c, a] => (c, a) | _ => (l, "")
    let m : R2.Read.RM Unit := match c with
      | "log" => R2.Read.log t (a.toNat?.getD 20)
      | "history" => R2.Read.history t a.toUTF8
      | "blame" => R2.Read.blame t a
      | "show" => R2.Read.showFile t a
      | "showc" => R2.Read.showChange t (a.toNat?.getD 0) a
      | _ => throw (9, "unknown")
    let (o, e) := R2.Read.run m
    IO.FS.writeBinFile s!"{out}/{k}.out" o
    IO.FS.writeFile s!"{out}/{k}.err" (match e with | none => "0\n" | some (x, msg) => s!"{x}\n{msg}\n")
  return 0

/-- C27-T-M2-R1 measurement: the bytes of each part of the change objects as
stored, and a tighter encoding of the same information written to `out` (ids as
deltas, anchors relative to the op, keys and agents by index into dictionaries,
an edit's key once per run of edits on it, a text's op id implied by its insert). -/
def structStats (obj tabs out : String) : IO UInt32 := do
  let om ← Mmap.open obj; let xm ← Mmap.open s!"{tabs}/changes"
  let vz (n : Nat) : ByteArray → ByteArray := BCodec.encNatB n
  let zz (a b : Nat) : Nat := if a ≥ b then 2 * (a - b) else 2 * (b - a) - 1
  let mut cur : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0] -- id+deps, reads, meta, ins, del, tree, text framing, text bytes, frame overhead
  let mut tight : ByteArray := .empty
  let mut paths : Std.HashMap Path Nat := {}
  let mut agents : Std.HashMap String Nat := {}
  let mut prevId := 0
  let mut miss := 0
  let h ← IO.FS.Handle.mk out .write
  for i in orderM xm do
    let some (_, k) := lookupM xm i | continue
    let some o := changeAtMS om xm i | continue
    let hd := (BCodec.list BCodec.nat).enc o.deps (BCodec.nat.enc o.id .empty)
    let rd := (BCodec.list pathB).enc o.reads .empty
    let mt := metaB.enc o.info .empty
    let mut ins := 0; let mut del := 0; let mut tre := 0
    for e in o.edits do
      let n := (ceditB.enc e .empty).size
      match e with
      | .line _ _ _ (.ins _ _) => ins := ins + n
      | .line _ _ _ (.del _) => del := del + n
      | .tree .. => tre := tre + n
    let tx := (BCodec.list (BCodec.prod BCodec.nat BCodec.barr)).enc o.texts .empty
    let tb := o.texts.foldl (fun a (_, b) => a + b.size) 0
    let edl := ((BCodec.list ceditB).enc o.edits .empty).size - ins - del - tre
    cur := #[cur[0]! + hd.size + edl, cur[1]! + rd.size, cur[2]! + mt.size, cur[3]! + ins, cur[4]! + del,
      cur[5]! + tre, cur[6]! + tx.size - tb, cur[7]! + tb, cur[8]! + (k - hd.size - rd.size - mt.size - edl - ins - del - tre - tx.size)]
    -- the tighter encoding
    let mut b := vz (zz o.id prevId) .empty
    prevId := o.id
    b := vz o.deps.length b
    for d in o.deps do b := vz (zz o.id d) b
    b := vz o.reads.length b
    for p in o.reads do
      match paths[p]? with
      | some x => b := vz (x + 1) b
      | none => b := (pathB.enc p (vz 0 b)); paths := paths.insert p paths.size
    match agents[o.info.agent]? with
    | some x => b := vz (x + 1) b
    | none => b := BCodec.string.enc o.info.agent (vz 0 b); agents := agents.insert o.info.agent agents.size
    b := BCodec.string.enc o.info.intent b
    -- runs of edits on one key
    let runs := o.edits.splitBy fun x y => x.key == y.key
    b := vz runs.length b
    let mut last := o.id
    let mut lastDel := 0
    let mut insIds : Array Nat := #[]
    for run in runs do
      let key := (run.head?.map CEdit.key).getD []
      let tree := run.any fun e => match e with | .tree .. => true | _ => false
      match paths[key]? with
      | some x => b := vz (x + 1) b
      | none => b := (pathB.enc key (vz 0 b)); paths := paths.insert key paths.size
      b := vz (2 * run.length + (if tree then 1 else 0)) b
      for e in run do
        match e with
        | .tree id r => b := trawB.enc r (vz id b)
        | .line _ _ id (.ins u v) =>
          let an (a : Mochi.Lines.Anchor) : Nat := match a with
            | .start => 0 | .stop => 1 | .atom x => 2 + zz x id
          b := vz (an v) (vz (an u) (vz (2 * zz id last) b))
          last := id; insIds := insIds.push id
        | .line _ _ id (.del x) =>
          b := vz (zz x lastDel) (vz (2 * zz id last + 1) b)
          last := id; lastDel := x
    -- texts: length only when they follow the inserts in order
    let inOrder := o.texts.map (·.1) == insIds.toList
    if !inOrder then miss := miss + 1
    b := vz (if inOrder then 0 else 1) b
    for (x, t) in o.texts do
      if !inOrder then b := vz x b
      b := vz t.size b
    tight := tight ++ b
    if tight.size > 1 <<< 22 then h.write tight; tight := .empty
  h.write tight
  let names := ["id+deps+edit list", "reads", "meta", "line inserts", "line deletes", "tree edits",
    "text framing (op id + length)", "text bytes", "other"]
  for (n, v) in names.zip cur.toList do IO.println s!"  {n}: {v}"
  IO.println s!"  structure (all but text bytes): {cur.foldl (· + ·) 0 - cur[7]!}"
  IO.println s!"  changes whose texts are not in insert order: {miss}; dictionary: {paths.size} keys, {agents.size} agents"
  return 0

/-- C27-T-M2: bring a mirror directory's tables up to its store (as `mochi mirror`). -/
def r2Refresh (dir : String) : IO UInt32 := do
  match ← R2.refresh dir with
  | .error e => IO.eprintln e; return 1
  | .ok (n, m) => IO.println s!"{n} changes; {m}"; return 0

def r2Build (dir : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  match ← R2.build dir with
  | some e => IO.eprintln e; return 1
  | none => IO.println s!"built in {(← IO.monoMsNow) - t0} ms"; return 0

/-- Every key of a rendered table, one per line. -/
def rtKeys (dir : String) : IO UInt32 := do
  let t ← Mmap.open s!"{dir}/rt"; let b ← Mmap.open s!"{dir}/rt.blob"
  for r in List.range (t.u64 8 / 4) do
    IO.println (String.fromUTF8! (b.slice (cellM t (4 * r)) (cellM t (4 * r + 1))))
  return 0

/-- The Lean read of one key: its value's bytes, or `ABSENT`. -/
def rtGet (dir key : String) : IO UInt32 := do
  let t ← Mmap.open s!"{dir}/rt"; let b ← Mmap.open s!"{dir}/rt.blob"
  match rtFind t b key.toUTF8 with
  | some (o, n) => (← IO.getStdout).write (b.slice o n)
  | none => IO.println "ABSENT"
  return 0

/-- One lookup and deps, in `mread lookup`/`deps` form. -/
def lookupOne (dir : String) (id : Nat) : IO UInt32 := do
  let xm ← Mmap.open s!"{dir}/changes"; let dx ← Mmap.open s!"{dir}/spans"; let ex ← Mmap.open s!"{dir}/deps"
  match lookupM xm id with
  | some (a, b) => IO.println s!"{a} {b}"
  | none => IO.println "none"
  IO.println ("\n".intercalate ((depsAtM dx ex id).map toString))
  return 0

/-- Build the tables of a store (as `mochi mirror` does). -/
def buildTabsOf (dir out : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let ix := ixL ob lb
  let some _ ← buildTabs out ix (depsList ob ix) | return 1
  IO.println s!"{ix.length} changes"
  return 0


section ConfTime
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge Mochi.Impl.Cli

def tm {α} (lbl : String) (f : Unit → α) (sz : α → Nat) : IO α := do
  let t0 ← IO.monoNanosNow
  let a := f ()
  let n := sz a
  IO.println s!"{lbl}: {((← IO.monoNanosNow) - t0) / 1000000} ms ({n})"
  return a

def confTime (dir flags : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/log")).toList
  let some (_, _, _, rows) := Mochi.Forge.Site.parseKeptS (← IO.FS.readFile flags) | throw (IO.userError "flags")
  let st ← match FState.load o l with | .ok st => pure st | .error e => throw (IO.userError e)
  let S ← tm "storeOfT" (fun _ => Forge.Thin.storeOfT st) (·.length)
  let M := mainOf st
  let src ← tm "srcWith" (fun _ => srcWith st S) (fun s => s.tree.length)
  let fo ← tm "files" (fun _ => Repo.files src) (fun o => (o.getD []).length)
  let es := depPairs S
  let reach := reachA (adjOf es) (S.length + 1) es
  let cf ← tm "conflictFiles" (fun _ => conflictFilesOn src ++ conflictFilesLenientOn src) (·.length)
  let dr ← tm "droppedHW" (fun _ => droppedHW src) (·.length)
  let _ ← tm "droppedHQ" (fun _ => droppedHQ src) (·.length)
  let _ ← tm "tree items" (fun _ => (treeConflicts src.tree).eraseDups.map (treeItem src)) (·.length)
  let _ ← tm "dropped items" (fun _ => dr.map (fun (f, cs) => droppedItem src f cs)) (·.length)
  let SW := S.map fun c' => (c', wsOf c')
  let tc ← tm "treeConflicts" (fun _ => treeConflicts src.tree) (·.length)
  let mut tw := 0
  let mut tr := 0
  let mut tl := 0
  for (i, fs) in rows do
    let some c := S.find? (·.id == i) | continue
    let t0 ← IO.monoNanosNow
    let wit := staleByW SW (Std.HashSet.ofList (M.takeWhile (· != i))) c (Std.HashSet.ofList c.reads) (reach c.id)
    let n1 := wit.length
    let t1 ← IO.monoNanosNow
    let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
    let n2 := res.getD 0
    let t2 ← IO.monoNanosNow
    let it := landingItemOnW src fo cf dr S SW M reach tc i fs
    let n3 := (it.map (·.text.length)).getD 0
    let t3 ← IO.monoNanosNow
    tw := tw + (t1 - t0)
    tr := tr + (t2 - t1)
    tl := tl + (t3 - t2)
    if (t3 - t0) > 300000000 then
      IO.println s!"  L{i}: wit {n1} ({(t1-t0)/1000000} ms) res {n2} ({(t2-t1)/1000000} ms) item {n3} ({(t3-t2)/1000000} ms) reads {c.reads.length}"
  IO.println s!"landings {rows.length}: staleByW {tw/1000000} ms, resolvedByR {tr/1000000} ms, whole items {tl/1000000} ms"
  let _ ← tm "itemsW" (fun _ => itemsW rows st) (fun r => match r with | .ok xs => xs.length | .error _ => 0)

end ConfTime

def mmapMain (args : List String) : IO UInt32 := do
  match args with
  | "files" :: fs =>
    let mut bad := 0
    for f in fs do
      let b ← checkFile f 0x9e3779b97f4a7c15
      IO.println s!"{f}: {b} mismatches"
      bad := bad + b
    return if bad == 0 then 0 else 1
  | ["random", nStr, dir] =>
    let N := nStr.toNat!
    let mut r : Rng := ⟨0x2545F4914F6CDD1D⟩
    let mut bad := 0
    for k in [0:N] do
      let (r1, a) := r.next; let (r2, b) := r1.next; r := r2
      let bytes : ByteArray ← match k % 3 with
        | 0 => pure ⟨(List.range (a % 300)).toArray.map fun j => ((b >>> (j % 57)) + j * 31).toUInt8⟩
        | 1 =>
          let cs := (List.range (a % 40)).map fun j => (b * (j + 1)) % (2 ^ 64)
          let e := encT cs
          pure (e.extract 0 (b % (e.size + 1)))
        | _ =>
          let cs := (List.range (a % 40)).map fun j => b + j
          let e := encT cs
          pure (if e.size > 0 then e.set! (b % e.size) (e[b % e.size]! ^^^ 0x5a) else e)
      let p := s!"{dir}/f{k}"
      IO.FS.writeBinFile p bytes
      let c ← checkFile p (a.toUInt64)
      if c != 0 then IO.println s!"{p}: {c} mismatches"
      bad := bad + c
      IO.FS.removeFile p
    IO.println s!"random: {N} files, {bad} mismatches"
    return if bad == 0 then 0 else 1
  | ["store", dir] => checkStore dir
  | ["conftime", dir, flags] => do confTime dir flags; return 0
  | ["write-ix", dir, out] =>
    let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
    let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
    IO.FS.writeBinFile out (encT (ixCells (ixL ob lb)))
    return 0
  | ["time", dir, ixPath] => timeStore dir ixPath
  | ["timeb", dir, ixPath] => timeStoreB dir ixPath
  | ["search", nStr, dir] => searchCheck nStr.toNat! dir
  | ["deps", nStr, dir] => depsRandom nStr.toNat! dir
  | ["depsstore", dir, out] => depsStore dir out
  | ["pasttime", out] => pastTime out
  | ["keys", nStr, dir] => keysRandom nStr.toNat! dir
  | ["keystore", dir, out] => keysStore dir out
  | ["keytime", out, p] => keysTime out p
  | ["showmem", dir, ix, which] => showMem dir ix which
  | ["writer", dir, out, seed] => writerTest dir out seed.toNat!
  | ["dumpreads", dir] => dumpReads dir
  | ["rtabs", dir, out] => rtabsOf dir out
  | ["rtkeys", dir] => rtKeys dir
  | ["opstats", obj, tabs] => opStats obj tabs
  | ["spancheck", obj, tabs] => spanCheck obj tabs
  | ["r2refresh", dir] => r2Refresh dir
  | ["r2build", dir] => r2Build dir
  | ["textstats", obj, tabs, out] => textStats obj tabs out
  | ["structstats", obj, tabs, out] => structStats obj tabs out
  | ["r2read", dir, cmds, out] => r2Read dir cmds out
  | ["rtget", dir, key] => rtGet dir key
  | ["lookupone", dir, id] => lookupOne dir id.toNat!
  | ["buildtabs", dir, out] => buildTabsOf dir out
  | ["mirrorh", file, seed] => mirrorHTest file seed.toNat!
  | ["headfold", dir] => headFoldTest dir
  | ["mirror", file, out, seed] => mirrorTest file out seed.toNat!
  | ["keylsm", dir, out, k, seed] => keyLsmTest dir out k.toNat! seed.toNat!
  | ["keylsmtime", dir, out, p] => keyLsmTime dir out p
  | ["write-ixs", dir, out] =>
    let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
    let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
    IO.FS.writeBinFile out (encIx (ixL ob lb))
    return 0
  | _ => IO.println "usage: mmapcheck files F... | random N DIR | store DIR | write-ix DIR OUT | time DIR IX"; return 2
