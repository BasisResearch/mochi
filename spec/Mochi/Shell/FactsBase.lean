import Mochi.Shell.LeanFacts

/-!
# The imported base, computed once per environment (trusted)

Every `leanfacts` pass starts from the constants the repository imports from
its toolchain and packages (`importedBase`): on a Mathlib project that is
about 430 000 constants, and projecting them (hashing every statement and
value, collecting every reference) took 41 s of each 55 s pass on PFR, before
a single module of the repository was looked at. None of it depends on the
repository: it is a function of the imported `.olean` files alone, and no
edit of the repository changes them.

So the projection is kept on disk, beside the module cache, and reused when
the environment it was computed from is the one in front of us. The **key**
records everything `importModules` read and everything that computed the
projection:

* this executable (path, size and modification time), so a `leanfacts`
  with a different projection or hash never reads another's file;
* the imports themselves, in order;
* for every module of the import closure, the `.olean` that `findOLean`
  resolves it to now, with that file's size and modification time. The
  toolchain and the search path act only through this resolution, so a
  different toolchain or search path that resolves anything differently
  misses.

A load recomputes the key from the file system (resolving every module again,
so an `.olean` that would now shadow a recorded one misses) and uses the file
only when the two keys are equal and the data's checksum holds. Otherwise the
base is projected as before and the file rewritten; a written file is read
back and compared with the projection before it is kept, so the codec is
checked on every write.

Trusted (`docs/TCB.md`): that an `.olean` with the same path, size and
modification time as when the projection was computed has the same contents.
That is the assumption `make` and Lake's own mtime checks rest on, and in the
E2 environment the packages are root-owned and read-only. Nothing about the
repository's own modules is cached here: they are elaborated, or reused under
the proved rule of `Facts/Incr.lean`, exactly as before.
-/

namespace Mochi.Shell.FactsBase

open Lean Mochi.Facts

/-! ## A byte codec for a `Raw` -/

def putU32 (b : ByteArray) (n : Nat) : ByteArray :=
  let n := n % 4294967296
  ((b.push (n % 256).toUInt8).push ((n / 256) % 256).toUInt8).push ((n / 65536) % 256).toUInt8
    |>.push ((n / 16777216) % 256).toUInt8

def putStr (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  (putU32 b u.size).append u

def kindByte : Facts.Kind → UInt8
  | .ax => 0 | .thm => 1 | .defn => 2 | .other => 3

def byteKind : UInt8 → Option Facts.Kind
  | 0 => some .ax | 1 => some .thm | 2 => some .defn | 3 => some .other | _ => none

/-- Every name a report mentions, each once, in first-seen order: what refs
are written as indexes into. -/
def nameTable (G : Raw) : Array String × Std.HashMap String Nat := Id.run do
  let mut arr : Array String := #[]
  let mut ix : Std.HashMap String Nat := {}
  for d in G do
    for n in d.name :: d.refs ++ d.file do
      unless ix.contains n do
        ix := ix.insert n arr.size
        arr := arr.push n
  return (arr, ix)

def encodeRaw (G : Raw) : ByteArray := Id.run do
  let (tbl, ix) := nameTable G
  let mut b := putU32 ByteArray.empty tbl.size
  for s in tbl do b := putStr b s
  b := putU32 b G.length
  for d in G do
    b := putU32 b (ix.getD d.name 0)
    b := b.push (kindByte d.kind)
    b := putStr b d.stmt
    match d.value with
    | some v => b := putStr (b.push 1) v
    | none => b := b.push 0
    b := putU32 b d.refs.length
    for r in d.refs do b := putU32 b (ix.getD r 0)
    b := putU32 b d.file.length
    for p in d.file do b := putU32 b (ix.getD p 0)
    b := b.push (if d.written then 1 else 0)
    b := putU32 (putU32 b d.line) d.endLine
  return b

/-- A reader over a byte array; every read is bounds-checked. -/
abbrev Rd := StateT Nat (ExceptT String Id)

def getU8 (b : ByteArray) : Rd UInt8 := do
  let p ← get
  if h : p < b.size then set (p + 1); return b[p] else throw "truncated"

def getU32 (b : ByteArray) : Rd Nat := do
  let p ← get
  if p + 4 ≤ b.size then
    set (p + 4)
    return b[p]!.toNat + 256 * b[p+1]!.toNat + 65536 * b[p+2]!.toNat + 16777216 * b[p+3]!.toNat
  else throw "truncated"

def getStr (b : ByteArray) : Rd String := do
  let n ← getU32 b
  let p ← get
  if p + n ≤ b.size then
    set (p + n)
    match String.fromUTF8? (b.extract p (p + n)) with
    | some s => return s
    | none => throw "bad utf-8"
  else throw "truncated"

def getName (b : ByteArray) (tbl : Array String) : Rd String := do
  let i ← getU32 b
  match tbl[i]? with
  | some s => return s
  | none => throw "bad name index"

def decodeRaw (b : ByteArray) : Rd Raw := do
  let nt ← getU32 b
  let mut tbl : Array String := Array.mkEmpty nt
  for _ in [0:nt] do tbl := tbl.push (← getStr b)
  let nd ← getU32 b
  let mut out : Array RawDecl := Array.mkEmpty nd
  for _ in [0:nd] do
    let name ← getName b tbl
    let some kind := byteKind (← getU8 b) | throw "bad kind"
    let stmt ← getStr b
    let value ← match ← getU8 b with
      | 0 => pure none
      | 1 => some <$> getStr b
      | _ => throw "bad value tag"
    let nr ← getU32 b
    let mut refs : Array String := Array.mkEmpty nr
    for _ in [0:nr] do refs := refs.push (← getName b tbl)
    let nf ← getU32 b
    let mut file : Array String := #[]
    for _ in [0:nf] do file := file.push (← getName b tbl)
    let written ← match ← getU8 b with
      | 0 => pure false
      | 1 => pure true
      | _ => throw "bad written tag"
    let line ← getU32 b
    let endLine ← getU32 b
    out := out.push ⟨name, kind, stmt, value, refs.toList, file.toList, written, line, endLine⟩
  return out.toList

/-! ## The key -/

def statLine (p : System.FilePath) : IO String := do
  if !(← p.pathExists) then return s!"{p}\tmissing"
  let m ← p.metadata
  return s!"{p}\t{m.byteSize}\t{m.modified.sec}.{m.modified.nsec}"

/-- What the projection was computed from, apart from the import closure:
this executable and the imports. The toolchain and search path are not
listed because they act only through which `.olean` each module resolves to,
and `closureKey` resolves every module again. -/
def headKey (imports : Array Import) : IO String := do
  let app ← IO.appPath
  return "\n".intercalate ([ "leanfacts-base 1", ← statLine app ] ++
    (imports.toList.map (s!"import {·.module}")))

/-- The closure part of the key: every module, the `.olean` it resolves to
now, and that file's size and modification time. -/
def closureKey (mods : Array Name) : IO String := do
  let mut out : Array String := #[]
  for m in mods do
    let p ← try findOLean m catch _ => pure ("?" : System.FilePath)
    out := out.push s!"{m}\t{← statLine p}"
  return "\n".intercalate out.toList

def fileFor (dir : System.FilePath) (head : String) : System.FilePath :=
  dir / s!"base-{(hash head).toNat}.bin"

/-- File layout: magic, head key, module names, closure key, checksum of the
data, data. -/
def magic : String := "mochi leanfacts base v1\n"

def render (head : String) (mods : Array Name) (closure : String) (G : Raw) : ByteArray :=
  let data := encodeRaw G
  let b := magic.toUTF8
  let b := putStr b head
  let b := putU32 b mods.size
  let b := mods.foldl (fun b m => putStr b m.toString) b
  let b := putStr b closure
  let b := putStr b s!"{hash data}"
  b.append data

/-- The name a module's string form parses back to. -/
def nameOfString (s : String) : Name := s.toName

/-- Read a base file: `some G` when its keys match the environment now and
its data's checksum holds. -/
def load (path : System.FilePath) (head : String) : IO (Option Raw) := do
  if !(← path.pathExists) then return none
  let b ← IO.FS.readBinFile path
  let m := magic.toUTF8
  if b.size < m.size || b.extract 0 m.size != m then return none
  let hdr : Rd (String × Array Name × String × String) := do
    let h ← getStr b
    let n ← getU32 b
    let mut mods : Array Name := #[]
    for _ in [0:n] do mods := mods.push (nameOfString (← getStr b))
    let c ← getStr b
    let k ← getStr b
    return (h, mods, c, k)
  match hdr.run m.size |>.run with
  | .error _ => return none
  | .ok ((h, mods, c, k), p) =>
    if h != head then return none
    if c != (← closureKey mods) then return none
    let data := b.extract p b.size
    if s!"{hash data}" != k then return none
    match (decodeRaw data).run 0 |>.run with
    | .ok (G, _) => return some G
    | .error _ => return none

/-- The environment's key, when a base file for these imports exists and its
recorded closure is still exactly what resolves now: the key a nodes file is
labelled with (`Shell/Olean.lean`). `none` when there is no current base file
(running `leanfacts` once makes one). -/
def envKeyOf (dir : System.FilePath) (imports : Array Import) : IO (Option String) := do
  let head ← headKey imports
  let path := fileFor dir head
  if !(← path.pathExists) then return none
  let b ← IO.FS.readBinFile path
  let m := magic.toUTF8
  if b.size < m.size || b.extract 0 m.size != m then return none
  let hdr : Rd (String × Array Name × String) := do
    let h ← getStr b
    let n ← getU32 b
    let mut mods : Array Name := #[]
    for _ in [0:n] do mods := mods.push (nameOfString (← getStr b))
    let c ← getStr b
    return (h, mods, c)
  match hdr.run m.size |>.run with
  | .error _ => return none
  | .ok ((h, mods, c), _) =>
    if h != head then return none
    if c != (← closureKey mods) then return none
    return some s!"{hash (h ++ "\n" ++ c)}"

/-- The imports the base is computed from: `Facts.externalImports`, sorted. -/
def canonImports (fs : List SrcFile) : List (List String) :=
  (Facts.externalImports fs).mergeSort fun a b => decide (".".intercalate a ≤ ".".intercalate b)

/-- The imported base, from the file when it is current, else projected and
written for next time. Returns the report and whether the file was used. -/
unsafe def importedBaseCached (dir : System.FilePath) (fs : List SrcFile) : IO (Raw × Bool) := do
  -- sorted, so the base does not depend on the order the files were listed
  -- in (a store's order for main, `readDir`'s for a workspace): one base, and
  -- one cache file, serves both
  let imports := (canonImports fs).toArray.map fun m =>
    ({ module := LeanFacts.nameOfComps m } : Import)
  let head ← headKey imports
  let path := fileFor dir head
  if (← IO.getEnv "LEANFACTS_NO_BASE_CACHE").isNone then
    if let some G ← load path head then return (G, true)
  enableInitializersExecution
  let env ← importModules imports {} (loadExts := true)
  let G := (LeanFacts.project env {}).toList
  let mods := env.header.moduleNames
  let bytes := render head mods (← closureKey mods) G
  IO.FS.createDirAll dir
  let tmp := path.withExtension s!"tmp{← IO.monoNanosNow}"
  IO.FS.writeBinFile tmp bytes
  -- read it back before keeping it: the codec is checked on every write
  if (← load tmp head) == some G then IO.FS.rename tmp path
  else
    IO.FS.removeFile tmp
    IO.eprintln "leanfacts: warning: the base cache did not read back equal; not kept"
  return (G, false)

end Mochi.Shell.FactsBase
