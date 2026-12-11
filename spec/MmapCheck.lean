import Mochi.Disk.IxFmt
import Mochi.Disk.ObjB
import Mochi.Disk.IxSearch
import Mochi.Disk.DepsTab
import Mochi.Disk.Reads
import Mochi.Disk.KeyTab
import Mochi.Disk.IxWrite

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
  | ["write-ixs", dir, out] =>
    let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
    let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
    IO.FS.writeBinFile out (encIx (ixL ob lb))
    return 0
  | _ => IO.println "usage: mmapcheck files F... | random N DIR | store DIR | write-ix DIR OUT | time DIR IX"; return 2
