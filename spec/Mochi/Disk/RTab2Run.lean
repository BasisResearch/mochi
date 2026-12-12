import Mochi.Disk.RTab2
import Mochi.Disk.Reads
import Mochi.Disk.DepsTab
import Mochi.Disk.CellsA

/-!
# C27-T-M2: writing the reader's tables (shell)

`build` writes format 2 (`Mochi.Disk.R2`) from a mirror's files; `update` brings
it up to the store: the new changes' rows appended, and only the files they wrote
(or, when the tree changed, the files that appeared) read again. Each run first
cuts every table back to `state` (a run that stopped half way), appends, rewrites
the file table, and writes `state` last.
-/

namespace Mochi.Disk.R2

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Forge Mochi.Disk

def blobs : List String := ["lines", "ekeys"]
/-- The appended tables, with `big` in slot 2 of the state's sizes and these in 3-8. -/
def tabs : List (String × Nat) := [("chg", 5), ("pairs", 2), ("ed", 6), ("el", 1), ("fl", 1), ("hk", 3)]

/-- The state file: store rows covered, the base of the writer lists, then the
two blob sizes (lines, ekeys), the cells of `big`, and the six tables' cells. -/
structure State where
  covered : Nat
  keysBase : Nat
  sizes : Array Nat

def State.enc (s : State) : String :=
  " ".intercalate ((s.covered :: s.keysBase :: s.sizes.toList).map toString) ++ "\n"

def State.dec (t : String) : Option State :=
  match (t.trimAscii.toString.splitOn " ").mapM String.toNat? with
  | some (c :: k :: rest) => if rest.length == 9 then some ⟨c, k, rest.toArray⟩ else none
  | _ => none

def readState (r : String) : IO (Option State) := do
  let b ← readArr s!"{r}/state"
  return (String.fromUTF8? b).bind State.dec

def blobSize (p : String) : IO Nat := do
  try return (← (System.FilePath.mk p).metadata).byteSize.toNat catch _ => return 0

/-- Cut every blob and table back to `s`; `false`: rebuild. -/
def recover (r : String) (s : State) : IO Bool := do
  for (n, i) in blobs.zipIdx do
    if (← blobSize s!"{r}/{n}") < s.sizes[i]! then return false
    if !(← truncatePath s!"{r}/{n}" s.sizes[i]!.toUInt64) then return false
  let some (_, cb) ← recoverTable s!"{r}/big" 2 (fun _ => s.sizes[2]!) | return false
  if cb != s.sizes[2]! then return false
  for ((n, w), i) in tabs.zipIdx do
    let some (_, c) ← recoverTable s!"{r}/{n}" w (fun _ => s.sizes[3 + i]!) | return false
    if c != s.sizes[3 + i]! then return false
  return true

/-- The mapped store of a mirror directory (`objects`, `log`, `tabs/`). -/
def openSrc (dir : String) (ws : Path → List ChangeId) : IO Src := do
  let om ← Mmap.open s!"{dir}/objects"
  let xm ← Mmap.open s!"{dir}/tabs/changes"
  let dx ← Mmap.open s!"{dir}/tabs/spans"
  let ex ← Mmap.open s!"{dir}/tabs/deps"
  let lb ← IO.FS.readBinFile s!"{dir}/log"
  let mainL := mainD lb
  return ⟨om, xm, dx, ex, (orderM xm).toArray, Std.HashSet.ofList mainL, mainL, ws⟩

/-- The head-line reads over a source (`Forge.HeadRun.HeadV`). -/
def headOf (S : Src) : HeadRun.HeadV :=
  let L := S.order.toList
  let pos := Mochi.Impl.Agent.posMap L
  let A := Mochi.Impl.Agent.ancRows (depsAtM S.dx S.ex) (fun d => pos[d]?) L
  let pb := Mochi.Impl.Agent.pastBits A (fun d => pos[d]?)
  ⟨S.get, L, S.mainL, S.ws, pb, #[]⟩

/-- Dependencies come earlier in store order (`HeadDisk.ordOK`: the head reads hold). -/
def ordOK (S : Src) : Bool :=
  let pos := Mochi.Impl.Agent.posMap S.order.toList
  S.order.toList.zipIdx.all fun (i, k) => (depsAtM S.dx S.ex i).all fun d => (pos[d]?).any (· < k)

def appendBlob (path : String) (b : ByteArray) : IO Bool := do
  if b.isEmpty then return true
  if (← writePath path b 3) != 0 then return false
  fsyncPath path

/-- Write the run's rows after `s`, then the file table, then the new state. -/
def commit (r : String) (s : State) (a : Acc) (covered kb : Nat)
    (fileT : ByteArray × ByteArray × ByteArray) : IO Bool := do
  for (n, b) in [("lines", a.lines), ("ekeys", a.ekeys)] do
    if !(← appendBlob s!"{r}/{n}" b) then return false
  if !(← appendCellsA s!"{r}/big" tabMagic s.sizes[2]! a.big) then return false
  for ((n, _), (cs, i)) in tabs.zip [(a.chg, 3), (a.pairs, 4), (a.ed, 5), (a.el, 6), (a.fl, 7), (a.hk, 8)] do
    if !(← appendCellsA s!"{r}/{n}" tabMagic s.sizes[i]! cs) then return false
  let (ft, fp, fi) := fileT
  if !(← replaceTable s!"{r}/fpaths" fp) then return false
  if !(← replaceTable s!"{r}/fino" fi) then return false
  if !(← replaceTable s!"{r}/files" ft) then return false
  let sizes := #[s.sizes[0]! + a.lines.size, s.sizes[1]! + a.ekeys.size, s.sizes[2]! + a.big.size,
    s.sizes[3]! + a.chg.size, s.sizes[4]! + a.pairs.size, s.sizes[5]! + a.ed.size, s.sizes[6]! + a.el.size,
    s.sizes[7]! + a.fl.size, s.sizes[8]! + a.hk.size]
  replaceTable s!"{r}/state" (State.enc ⟨covered, kb, sizes⟩).toUTF8

def accOf (s : State) : Acc :=
  Acc.empty #[s.sizes[0]!, s.sizes[2]! / 2, s.sizes[1]!, s.sizes[3]! / 5, s.sizes[5]! / 6, s.sizes[6]!,
    s.sizes[7]!, s.sizes[8]! / 3]

/-- The text spans of every op so far, for the deletes (op ids rise in store order,
so a packed sorted table searched by halves; any id out of order goes in `extra`). -/
structure OpTab where
  b : ByteArray := .empty
  n : Nat := 0
  last : Nat := 0
  extra : Std.HashMap Nat (Nat × Nat) := {}

def pushU64B (b : ByteArray) (x : Nat) : ByteArray := pushU64 b x

def OpTab.add (t : OpTab) (x off len : Nat) : OpTab :=
  if t.n == 0 || x > t.last then
    { t with b := pushU64B (pushU64B (pushU64B t.b x) off) len, n := t.n + 1, last := x }
  else { t with extra := t.extra.insert x (off, len) }

def OpTab.find (t : OpTab) (x : Nat) : Option (Nat × Nat) := Id.run do
  if let some v := t.extra[x]? then return some v
  let mut lo := 0
  let mut hi := t.n
  while lo < hi do
    let mid := (lo + hi) / 2
    let v := rdU64 t.b (24 * mid)
    if v == x then return some (rdU64 t.b (24 * mid + 8), rdU64 t.b (24 * mid + 16))
    if v < x then lo := mid + 1 else hi := mid
  return none

/-- Decoded changes and their text spans kept across files (a change writing many
files is decoded once, not once per file), dropped when the objects behind them
pass `cap` bytes. -/
structure FCache where
  objs : Std.HashMap ChangeId (Option CObj) := {}
  texts : TCache := {}
  bytes : Nat := 0

def cacheCap : Nat := 32 * 1024 * 1024

/-- One file's rows, its writers decoded through the cache. -/
def addFileC (a : Acc) (S : Src) (H : HeadRun.HeadV) (chgOf : ChangeId → Option Nat) (f : Nat)
    (c : FCache) : (Acc × Nat × Nat × Nat × Nat × Nat) × FCache := Id.run do
  let mut c := c
  for w in HeadRun.mainW H (fileKey f) do
    if !c.objs.contains w then
      let n := ((S.span w).map (·.2)).getD 0
      if c.bytes + n > cacheCap then c := {}
      c := { c with objs := c.objs.insert w (S.get w), bytes := c.bytes + n }
  let objs := c.objs
  let H' := { H with get := fun i => (objs[i]?).getD (S.get i) }
  let (r, tc) := a.addFile S H' chgOf f c.texts
  return (r, { c with texts := tc })

/-- The writers of every key, from every change (store order). -/
def writersAll (S : Src) : Std.HashMap Path (List ChangeId) :=
  let W := S.order.foldl (fun (W : Std.HashMap Path (Array ChangeId)) i =>
    match S.get i with
    | none => W
    | some o => (o.edits.map LogF.cpath).eraseDups.foldl (fun W p => W.insert p ((W.getD p #[]).push i)) W) {}
  W.fold (fun m p a => m.insert p a.toList) {}

/-- **Build** the tables of the mirror in `dir` from scratch. -/
def build (dir : String) : IO (Option String) := do
  let r := s!"{dir}/r"
  IO.FS.createDirAll r
  let S0 ← openSrc dir (fun _ => [])
  let W := writersAll S0
  let S := { S0 with ws := fun p => W.getD p [] }
  if !ordOK S then return some "a change's dependency comes after it in store order"
  let s0 : State := ⟨0, 0, #[0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  let mut a := accOf s0
  let mut ops : OpTab := {}
  let mut chgOf : Std.HashMap ChangeId Nat := {}
  for i in S.order do
    let some o := S.get i | return some s!"change {i} is in the index but cannot be read"
    if S.main.contains i && !isMerge o then
      chgOf := chgOf.insert i a.chgRows
      a := a.addChange S ops.find o
    if let some (p, n) := S.span i then
      if let some l := textSpans (S.om.slice p n) then
        ops := l.foldl (fun t (x, o, k) => t.add x (p + o) k) ops
  let H := headOf S
  let some fs := HeadRun.filesH H | return some "the head tree is conflicted"
  let mut rows := #[]
  let mut fc : FCache := {}
  for (f, p) in fs do
    let ((a', st, ls, ln, hs, hn), fc') := addFileC a S H (fun c => chgOf[c]?) f fc
    a := a'
    fc := fc'
    rows := rows.push (p, f, st, ls, ln, hs, hn)
  for n in blobs ++ "big" :: tabs.map (·.1) do
    if !(← replaceTable s!"{r}/{n}" (if blobs.contains n then .empty else encTM tabMagic [])) then
      return some s!"writing {n} failed"
  if !(← writeBase r W S.order.size) then return some "writing the writer lists failed"
  if !(← commit r s0 a S.order.size S.order.size (fileTabs rows.toList)) then return some "writing the tables failed"
  return none

/-- The `files` rows on disk, by inode. -/
def oldFiles (r : String) : IO (Std.HashMap Nat (Nat × Nat × Nat × Nat × Nat)) := do
  let t ← Mmap.open s!"{r}/files"
  let n := t.u64 8 / 8
  let mut m := {}
  for k in [0:n] do
    let c (j : Nat) := cellM t (8 * k + j)
    m := m.insert (c 2) (c 3, c 4, c 5, c 6, c 7)
  return m

/-- **Update** the tables to the mirror's store: `none` when done, `some why` when a
rebuild is needed instead. -/
def update (dir : String) (K : Nat := 64) : IO (Option String) := do
  let r := s!"{dir}/r"
  let some s ← readState r | return some "no state"
  if !(← recover r s) then return some "the tables could not be cut back to the state"
  let some base ← openBase r | return some "no writer lists"
  let S0 ← openSrc dir (fun _ => [])
  if S0.order.size < s.covered || base.b != s.keysBase then return some "the store is behind the tables"
  let delta := S0.order.toList.drop base.b
  let S := { S0 with ws := writersLsm base.cm base.kb base.dx base.ex S0.om S0.xm delta }
  if !ordOK S then return some "a change's dependency comes after it in store order"
  let ct ← Mmap.open s!"{r}/chg"
  let mut chgOf : Std.HashMap ChangeId Nat := {}
  for k in [0:ct.u64 8 / 5] do chgOf := chgOf.insert (cellM ct (5 * k + 2)) k
  -- a change lands in a later log record than the one storing it: the changes to add
  -- are the landed ones without a row, and they must all come after the last change
  -- with a row in store order (the full build's order); else rebuild
  let pos := Mochi.Impl.Agent.posMap S.order.toList
  let last := chgOf.fold (fun m i _ => max m ((pos[i]?).map (· + 1) |>.getD 0)) 0
  let mut newIds := #[]
  for (i, k) in S.order.toList.zipIdx do
    if S.main.contains i && !chgOf.contains i then
      if (S.get i).all (!isMerge ·) then
        if k < last then return some s!"change {i} landed after a change stored later than it"
        newIds := newIds.push i
  if newIds.isEmpty then -- only stored, nothing landed: the answers are unchanged
    if s.covered == S.order.size then return none
    let ok ← replaceTable s!"{r}/state" (State.enc { s with covered := S.order.size }).toUTF8
    return if ok then none else some "writing the state failed"
  let mut a := accOf s
  let mut touched : Std.HashSet Nat := {}
  let mut treeW := false
  for i in newIds do
    let some o := S.get i | return some s!"change {i} cannot be read"
    let keys := (o.edits.map LogF.cpath).eraseDups
    -- the texts of the ops it deletes: from the earlier writers of those keys
    let ops := keys.foldl (fun m p => (S.ws p).foldl (fun m w => if w == i then m else
      (S.texts w).fold (fun m x v => m.insert x v) m) m) ({} : Std.HashMap Nat (Nat × Nat))
    chgOf := chgOf.insert i a.chgRows
    a := a.addChange S (fun x => ops[x]?) o
    for p in keys do
      if let some f := inodeOf p then touched := touched.insert f
      if p == treePath then treeW := true
  let H := headOf S
  let some fs := HeadRun.filesH H | return some "the head tree is conflicted"
  let old ← oldFiles r
  let mut rows := #[]
  let mut fc : FCache := {}
  for (f, p) in fs do
    match old[f]?, touched.contains f with
    | some (st, ls, ln, hs, hn), false => rows := rows.push (p, f, st, ls, ln, hs, hn)
    | _, _ =>
      let ((a', st, ls, ln, hs, hn), fc') := addFileC a S H (fun c => chgOf[c]?) f fc
      a := a'
      fc := fc'
      rows := rows.push (p, f, st, ls, ln, hs, hn)
  let _ := treeW
  -- the writer lists: rebase when the delta passes K
  let mut kb := base.b
  if delta.length > K then
    if !(← rebase r base S.om S.xm delta) then return some "rebasing the writer lists failed"
    kb := base.b + delta.length
  if !(← commit r s a S.order.size kb (fileTabs rows.toList)) then return some "writing the tables failed"
  return none

/-- **After a sync**: the index tables extended with the new changes (else rebuilt),
then the reader's tables updated (else rebuilt). The number of changes and what
was done, or why it failed. -/
def refresh (dir : String) : IO (Except String (Nat × String)) := do
  let t1 ← IO.monoMsNow
  let lb ← IO.FS.readBinFile s!"{dir}/log"
  let subs := ((readRecords Codec.bytes lb.toList).1.getD []).filter fun r => (landId r).isNone
  -- the index: only the frames after the last indexed one are read and hashed (the
  -- objects file is append-only); any surprise and it is rebuilt from all of them
  let mut ext := false
  let mut rows := 0
  if let some t ← recoverTabs s!"{dir}/tabs" then
    if t.rows ≤ subs.length then
      let xm ← Mmap.open s!"{dir}/tabs/changes"
      let om ← Mmap.open s!"{dir}/objects"
      let start := if t.rows == 0 then 0 else
        (List.range t.rows).foldl (fun m k => max m (cellM xm (3 * k + 1) + cellM xm (3 * k + 2) + 8)) 0
      if start ≤ om.size then
        let tail := om.slice start (om.size - start)
        let nw := ixWith tail (objLocs tail) (subs.drop t.rows)
        if nw.length + t.rows == subs.length then
          let nwA := nw.map fun (i, p, n) => (i, p + start, n)
          ext := (← extendTabs t nwA (depsList tail nw)).isSome
          rows := subs.length
  if !ext then
    let ob ← IO.FS.readBinFile s!"{dir}/objects"
    let ix := ixL ob lb
    let some _ ← buildTabs s!"{dir}/tabs" ix (depsList ob ix) | return .error "writing the index tables failed"
    rows := ix.length
  let t2 ← IO.monoMsNow
  let mut how := "updated"
  if let some why ← update dir then
    if let some e ← build dir then return .error s!"the reader's tables: {e}"
    how := s!"rebuilt ({why})"
  return .ok (rows, s!"index {if ext then "extended" else "rebuilt"} {t2 - t1} ms, reader tables {how} {(← IO.monoMsNow) - t2} ms")

end Mochi.Disk.R2
