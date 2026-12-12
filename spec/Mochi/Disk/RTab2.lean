import Mochi.Disk.IxWrite
import Mochi.Disk.KeyLsm
import Mochi.Disk.KeyWrite
import Mochi.Disk.RTab
import Mochi.Forge.HeadDiskRun
import Mochi.Forge.CliText
import Mochi.Hot.AncBits

/-!
# C27-T-M2: the reader's tables, kept per landing (format 2)

`mread`'s answers, laid out so a landing appends and rewrites only what it
changes, and so no text is copied: a line's bytes are a span of the mirror's
`objects` file (`textSpans`), read in place.

In `DIR/r` (all cell tables are `encTM tabMagic`, rows of fixed width):
* `lines` (bytes, appended): `mochi log`'s line of each landed change that is not
  a merge, in store order (`CliText.changeLine`, then a newline).
* `chg` (5 cells, appended): per such change: end of its line in `lines`, the
  length of its blame prefix (`"{id} {agent} "` padded as the client pads), its
  id, its first row in `ed`, its number of edits.
* `pairs` (2 cells, appended): (inode, `chg` row) for each file key it wrote:
  a path's history is read from these and the file table (`Views.history`).
* `ed` (6 cells, appended): per edit of a change (`Views.editsOf` order): inode + 1
  (0: not a file key), label span in `ekeys` (`(tree)` or `(key)`, printed when
  the file is not live), first row in `el`, deleted count, inserted count.
* `el`, `fl` (1 cell each, appended): a line's text as one cell (`cellOf`): its
  span in `objects` (bits 0-36 offset, 37-61 length) and bit 63 when the bytes are
  not UTF-8, so the reader prints them as the forge's `lineText` does (each byte
  the character of that code point); a span that does not fit has bit 62 and the
  row of `big` (2 cells: offset, length with bit 63). No text is stored twice.
  `el`: the deleted then inserted lines of each edit; `fl`: each head line of each
  live file (its raw bytes for `show PATH`, its text for `blame`).
* `hk` (3 cells, appended): a blame hunk: first `fl` row, line count, `chg` row.
* `files` (8 cells, rewritten) sorted by path bytes, paths in `fpaths`: path span,
  inode, state (bit 0: no blame, bit 1: no bytes), first `fl` row, line count,
  first `hk` row, hunk count; `fino` (2 cells, rewritten): (inode, `files` row)
  sorted by inode.
* `state` (rewritten last, the commit point): the store rows covered and each
  table's size, so a sync that stopped half way is cut back to it.
-/

namespace Mochi.Disk.R2

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo Mochi.Disk

/-! ## Text spans of an object, in place -/

def objHead : BCodec (Codec.prod Codec.nat (Codec.prod (Codec.list Codec.nat) (Codec.prod (Codec.list pathC)
    (Codec.prod metaC (Codec.list cedit))))) :=
  BCodec.prod BCodec.nat (BCodec.prod (BCodec.list BCodec.nat) (BCodec.prod (BCodec.list pathB)
    (BCodec.prod metaB (BCodec.list ceditB))))

/-- Each text of an object's encoding `arr`: (op id, offset in `arr`, length). -/
def textSpans (arr : ByteArray) : Option (List (Nat × Nat × Nat)) := do
  let (_, j) ← objHead.dec arr 0
  let (n, j) ← BCodec.decNatB arr j
  go n j []
where
  go : Nat → Nat → List (Nat × Nat × Nat) → Option (List (Nat × Nat × Nat))
    | 0, _, acc => some acc.reverse
    | k + 1, j, acc => do
      let (x, j) ← BCodec.decNatB arr j
      let (len, j) ← BCodec.decNatB arr j
      if j + len ≤ arr.size then go k (j + len) ((x, j, len) :: acc) else none

/-- The forge's text of a line (`Views.lineText`) when the bytes are not UTF-8. -/
def lossyOf (b : ByteArray) : Option ByteArray :=
  match String.fromUTF8? b with
  | some _ => none
  | none => some (String.ofList (b.toList.map fun u => Char.ofNat u.toNat)).toUTF8

def flag : Nat := 2 ^ 63

/-! ## What the tables are built from -/

/-- The mapped store: objects, index, dependencies, and a change's writers. -/
structure Src where
  om : Mmap
  xm : Mmap
  dx : Mmap
  ex : Mmap
  order : Array ChangeId
  main : Std.HashSet ChangeId
  mainL : List ChangeId
  ws : Path → List ChangeId

def Src.get (S : Src) (i : ChangeId) : Option CObj := changeAtMS S.om S.xm i

/-- An object's payload span in `objects`. -/
def Src.span (S : Src) (i : ChangeId) : Option (Nat × Nat) := lookupM S.xm i

/-- The text spans of change `i`, absolute in `objects`. -/
def Src.texts (S : Src) (i : ChangeId) : Std.HashMap Nat (Nat × Nat) :=
  match S.span i with
  | none => {}
  | some (p, n) => match textSpans (S.om.slice p n) with
    | none => {}
    | some l => l.foldl (fun m (x, o, k) => m.insert x (p + o, k)) {}

def isMerge (o : CObj) : Bool := o.edits.isEmpty && o.info.intent == "merge heads"

/-- The file key's inode, if `p` is one. -/
def inodeOf (p : Path) : Option Nat :=
  match p with
  | ["f", s] => s.toNat?.bind fun n => if toString n == s then some n else none
  | _ => none

def labelOf (p : Path) : String :=
  if p = treePath then "(tree)" else "(" ++ Mochi.Impl.Cli.pathStr p ++ ")"

/-- `mochi log`'s line of a change, from its id and meta (`CliText.changeLine`
reads only these fields). -/
def lineOf (i : ChangeId) (m : Meta) : String :=
  CliText.changeLine (.obj [("id", .num i), ("agent", .str m.agent), ("intent", .str m.intent)])

def prefixLen (i : ChangeId) (m : Meta) : Nat :=
  (s!"{CliText.lpad 5 (toString i)} {CliText.pad 14 (CliText.who m.agent)} ").utf8ByteSize

/-! ## The accumulator: what one run appends -/

structure Acc where
  lines : ByteArray
  big : Array Nat
  ekeys : ByteArray
  chg : Array Nat
  pairs : Array Nat
  ed : Array Nat
  el : Array Nat
  fl : Array Nat
  hk : Array Nat
  /-- what is already on disk before this run -/
  base : Array Nat  -- lines, big rows, ekeys, chg rows, ed rows, el rows, fl rows, hk rows

def Acc.empty (base : Array Nat) : Acc := ⟨.empty, #[], .empty, #[], #[], #[], #[], #[], #[], base⟩

def Acc.linesEnd (a : Acc) : Nat := a.base[0]! + a.lines.size
def Acc.chgRows (a : Acc) : Nat := a.base[3]! + a.chg.size / 5
def Acc.edRows (a : Acc) : Nat := a.base[4]! + a.ed.size / 6
def Acc.elRows (a : Acc) : Nat := a.base[5]! + a.el.size
def Acc.flRows (a : Acc) : Nat := a.base[6]! + a.fl.size
def Acc.bigRows (a : Acc) : Nat := a.base[1]! + a.big.size / 2
def Acc.hkRows (a : Acc) : Nat := a.base[7]! + a.hk.size / 3

def esc : Nat := 2 ^ 62

/-- A span's cell when it fits: offset, length, and whether the bytes are not UTF-8. -/
def cellOf (o n : Nat) (lat : Bool) : Option Nat :=
  if o < 2 ^ 37 ∧ n < 2 ^ 25 then some (o + n * 2 ^ 37 + lat.toNat * flag) else none

/-- A text span's cell (a row of `big` when it does not fit one cell). -/
def Acc.span (a : Acc) (om : Mmap) (s : Option (Nat × Nat)) : Acc × Nat :=
  match s with
  | none => (a, 0)
  | some (o, n) =>
    let lat := (String.fromUTF8? (om.slice o n)).isNone
    match cellOf o n lat with
    | some c => (a, c)
    | none => ({ a with big := a.big.push o |>.push (n + lat.toNat * flag) }, esc + a.bigRows)

/-! ## One change -/

/-- Append change `o` (landed, not a merge): its line, row, pairs and edits.
`opSpan x`: the text span of a deleted op. -/
def Acc.addChange (a : Acc) (S : Src) (opSpan : Nat → Option (Nat × Nat)) (o : CObj) : Acc := Id.run do
  let mut a := a
  let k := a.chgRows
  let ln := lineOf o.id o.info ++ "\n"
  a := { a with lines := a.lines ++ ln.toUTF8 }
  let keys := (o.edits.map LogF.cpath).eraseDups
  let edStart := a.edRows
  let own := S.texts o.id
  for p in keys do
    let ops := o.edits.filter fun e => LogF.cpath e == p
    let dels := ops.filterMap fun e => match e with | .line _ _ _ (.del x) => some x | _ => none
    let ins := ops.filterMap fun e => match e with | .line _ _ i (.ins _ _) => some i | _ => none
    let lab := (labelOf p).toUTF8
    let lo := a.base[2]! + a.ekeys.size
    a := { a with ekeys := a.ekeys ++ lab }
    let elStart := a.elRows
    for x in dels do
      let (a', c) := a.span S.om (opSpan x); a := { a' with el := a'.el.push c }
    for x in ins do
      let (a', c) := a.span S.om own[x]?; a := { a' with el := a'.el.push c }
    let ino := inodeOf p
    a := { a with ed := a.ed ++ #[(ino.map (· + 1)).getD 0, lo, lab.size, elStart, dels.length, ins.length] }
    if let some f := ino then a := { a with pairs := a.pairs.push f |>.push k }
  a := { a with chg := a.chg ++ #[a.linesEnd, prefixLen o.id o.info, o.id, edStart, keys.length] }
  return a

/-! ## One file -/

/-- A live file's row (without its path): state, lines, hunks; its head lines and
blame hunks appended. `chgOf`: a change's `chg` row. -/
abbrev TCache := Std.HashMap ChangeId (Std.HashMap Nat (Nat × Nat))

def Acc.addFile (a : Acc) (S : Src) (H : HeadRun.HeadV) (chgOf : ChangeId → Option Nat) (f : Nat)
    (cache0 : TCache := {}) : (Acc × Nat × Nat × Nat × Nat × Nat) × TCache := Id.run do
  let W := HeadRun.mainW H (fileKey f)
  let (E, doc) := HeadRun.docH H H.get f W
  let some d := doc | return ((a, 3, 0, 0, 0, 0), cache0)
  let mut a := a
  let mut cache : TCache := cache0
  let flStart := a.flRows
  let mut owners : Array (Option ChangeId) := #[]
  let mut noText := false
  for x in d do
    let ow : Option ChangeId := match E.ops[x]? with
      | some co => match co.raw with | .ins _ _ => some co.chg | .del _ => none
      | none => none
    owners := owners.push ow
    let sp : Option (Nat × Nat) := match ow with
      | none => none
      | some c =>
        let m := match cache[c]? with | some m => m | none => S.texts c
        m[x]?
    if let some c := ow then
      if !cache.contains c then cache := cache.insert c (S.texts c)
    if sp.isNone then noText := true
    let (a', c) := a.span S.om sp
    a := { a' with fl := a'.fl.push c }
  let noBlame := owners.any (·.isNone)
  let hkStart := a.hkRows
  let mut nh := 0
  if !noBlame then
    let mut i := 0
    while i < owners.size do
      let c := owners[i]!.getD 0
      let mut j := i + 1
      while j < owners.size && owners[j]!.getD 0 == c do j := j + 1
      a := { a with hk := a.hk ++ #[flStart + i, j - i, (chgOf c).getD 0] }
      nh := nh + 1
      i := j
  let st := (if noBlame then 1 else 0) + (if noText then 2 else 0)
  return ((a, st, flStart, d.length, hkStart, nh), cache)

/-! ## The file table -/

/-- `files`, `fpaths` and `fino` from the live files' rows. -/
def fileTabs (rows : List (List String × Nat × Nat × Nat × Nat × Nat × Nat)) : ByteArray × ByteArray × ByteArray :=
  let sorted := (rows.toArray.qsort fun a b =>
    bytesLt (Mochi.Impl.Cli.pathStr a.1).toUTF8.toList (Mochi.Impl.Cli.pathStr b.1).toUTF8.toList).toList
  let (cells, blob, ino, _) := sorted.foldl (fun (acc : Array Nat × ByteArray × Array (Nat × Nat) × Nat) r =>
    let (p, f, st, ls, ln, hs, hn) := r
    let pb := (Mochi.Impl.Cli.pathStr p).toUTF8
    (acc.1 ++ #[acc.2.1.size, pb.size, f, st, ls, ln, hs, hn], acc.2.1 ++ pb, acc.2.2.1.push (f, acc.2.2.2), acc.2.2.2 + 1))
    (#[], .empty, #[], 0)
  let inoS := (ino.qsort fun a b => a.1 < b.1).toList.flatMap fun (f, r) => [f, r]
  (encTM tabMagic cells.toList, blob, encTM tabMagic inoS)

end Mochi.Disk.R2
