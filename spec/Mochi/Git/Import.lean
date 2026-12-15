import Mochi.Git.Object
import Mochi.Tree.Basic
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# git trees ↔ Mochi trees

The import reads a git tree out of an object store and turns it into a Mochi
tree: one `mk` op per entry (`Mochi.Tree`), plus each file's mode and
content. The export reads the Mochi tree back through its semantics
(`Tree.run … |>.live`), lists each directory's children, sorts them in git's
order and encodes git objects.

Two steps, each with a theorem:

1. `resolve`: from a hash to a `Node`, the git tree with every hash resolved.
   It checks what it reads: each object decodes, each tree is in git's
   canonical order, each name is UTF-8. `resolve_sound`: encoding the node
   gives back the hash and exactly the objects in the store.
2. `toSnap` / `exportDir`: a node becomes Mochi ops and comes back unchanged
   (`exportDir_toSnap`).

`put_get` composes them: importing a tree and exporting the result gives
the same root hash and only objects that are in git's store, byte for byte.
This is the PutGet law of the git ↔ Mochi lens.

The object store is any function `fetch` from hashes to bytes. The
theorems assume only that it is `Verified`: what it returns under `h`
hashes to `h`. `Store.lean` builds a verified store from untrusted input by
hashing each object, so nothing about git or the I/O shell is trusted.
-/

namespace Mochi.Git

/-- A hash function on object bytes and its digest length. -/
structure HashFn where
  len : Nat
  digest : ByteArray → Bytes

/-- Every object `fetch` returns hashes to the key it was asked for. -/
def Verified (H : HashFn) (fetch : Bytes → Option ByteArray) : Prop :=
  ∀ h b, fetch h = some b → H.digest b = h

inductive Content
  | blob (data : ByteArray)
  /-- A submodule entry: the hash of a commit in another repository. -/
  | gitlink (commit : Bytes)
  deriving DecidableEq

/-- A git tree with every hash resolved. -/
inductive Node
  | file (mode : Bytes) (c : Content)
  | dir (es : List (String × Node))

def dirMode : Bytes := ascii "40000"
/-- A GITLINK (a submodule commit), which the importer skips -- not a symlink. -/
def linkMode : Bytes := ascii "160000"
def exeMode : Bytes := ascii "100755"
/-- Git's symlink: the blob's bytes are the link target. -/
def symlinkMode : Bytes := ascii "120000"

/-- **The kind git's mode means** (C27-R-modes): 100755 is an executable file, 120000 a
symlink whose target is its content, anything else a plain file. This is where `mogi import`
reads a mode instead of dropping it, which is what made the mirror's keepmodes the only source
of a mode in the first place. -/
def kindOfMode (m : Bytes) : Tree.Kind :=
  if m == exeMode then .exe else if m == symlinkMode then .link else .file

/-- and the mode a kind means, for the export. -/
def modeOfKind : Tree.Kind → Bytes
  | .exe => exeMode
  | .link => symlinkMode
  | .dir => dirMode
  | .file => ascii "100644"

def Node.mode : Node → Bytes
  | .file m _ => m
  | .dir _ => dirMode

def Node.isDir : Node → Bool
  | .file .. => false
  | .dir _ => true

/-- The bytes of a name. -/
def nameBytes (n : String) : Bytes := n.toUTF8.data.toList

/-! ## git's order on tree entries

Names compare bytewise, and a directory compares as if its name ended in
`/` (`base_name_compare` in git's `tree.c`). -/

def gitKey (name : Bytes) (isDir : Bool) : Bytes := if isDir then name ++ [0x2f] else name

/-- Strict lexicographic order; a proper prefix is smaller. -/
def lexLt : Bytes → Bytes → Bool
  | [], _ :: _ => true
  | _, [] => false
  | a :: x, b :: y => a < b || (a == b && lexLt x y)

def Entry.key (e : Entry) : Bytes := gitKey e.name (e.mode == dirMode)

/-- Each entry strictly before the next. -/
def sortedBy {α : Type} (key : α → Bytes) : List α → Bool
  | a :: b :: r => lexLt (key a) (key b) && sortedBy key (b :: r)
  | _ => true

/-- A name git accepts in a tree: nonempty, no `/`, no NUL, not `.` or `..`. -/
def validName (n : Bytes) : Bool :=
  n != [] && !n.contains 0x2f && !n.contains 0 && n != ascii "." && n != ascii ".."

/-- What the import requires of a tree object. -/
def canonical (es : List Entry) : Bool :=
  sortedBy Entry.key es && es.all (fun e => validName e.name)

/-! ## Step 1: resolve hashes -/

def utf8Name (b : Bytes) : Except String String :=
  match String.fromUTF8? b.toByteArray with
  | some s => .ok s
  | none => .error "tree entry name is not UTF-8"

/-- Read the tree `h` with at most `fuel` levels of directories. -/
def resolve (H : HashFn) (fetch : Bytes → Option ByteArray) : Nat → Bytes → Except String (List (String × Node))
  | 0, _ => .error "tree too deep"
  | k + 1, h => do
    let some b := fetch h | .error "missing tree object"
    let some (.tree es) := Obj.decode H.len b | .error "not a tree object"
    unless canonical es do .error "tree object is not canonical"
    es.mapM fun e => do
      let name ← utf8Name e.name
      if e.mode = dirMode then
        let sub ← resolve H fetch k e.hash
        pure (name, .dir sub)
      else if e.mode = linkMode then
        pure (name, .file e.mode (.gitlink e.hash))
      else
        let some b := fetch e.hash | .error "missing blob object"
        let some (.blob d) := Obj.decode H.len b | .error "not a blob object"
        pure (name, .file e.mode (.blob d))

mutual
/-- A node's hash and the objects that encode it. -/
def encodeNode (H : HashFn) : Node → Bytes × List (Bytes × ByteArray)
  | .file _ (.blob d) =>
    let o := (Obj.blob d).encode
    (H.digest o, [(H.digest o, o)])
  | .file _ (.gitlink h) => (h, [])
  | .dir es =>
    let r := encodeEntries H es
    let o := (Obj.tree r.1).encode
    (H.digest o, (H.digest o, o) :: r.2)

/-- A directory's entries and the objects below them. -/
def encodeEntries (H : HashFn) : List (String × Node) → List Entry × List (Bytes × ByteArray)
  | [] => ([], [])
  | (n, c) :: r =>
    let a := encodeNode H c
    let b := encodeEntries H r
    (⟨c.mode, nameBytes n, a.1⟩ :: b.1, a.2 ++ b.2)
end

/-- The key of a resolved entry. -/
def nodeKey (e : String × Node) : Bytes := gitKey (nameBytes e.1) e.2.isDir

mutual
/-- Every directory's entries are in git's order. -/
def Node.Sorted : Node → Prop
  | .file .. => True
  | .dir es => sortedBy nodeKey es = true ∧ Entries.Sorted es

def Entries.Sorted : List (String × Node) → Prop
  | [] => True
  | (_, c) :: r => c.Sorted ∧ Entries.Sorted r
end

/-! ## Step 2: Mochi trees -/

open Tree in
/-- A Mochi tree and its files' modes and contents. -/
structure Snap where
  ops : List Tree.Op
  data : List (Tree.Inode × Bytes × Content)

open Tree in
mutual
/-- The ops for `n` called `name` in `p`, ids from `next`. Each op's past is
its ancestor directories, the least a valid history allows. Returns the ops,
the file data and the next free id. -/
def opsNode (p : Parent) (past : List OpId) (next : Nat) (name : String) :
    Node → List Op × List (Inode × Bytes × Content) × Nat
  | .file m c => ([⟨next, .mk p name (kindOfMode m), past⟩], [(next, m, c)], next + 1)
  | .dir es =>
    let r := opsEntries (.inode next) (past ++ [next]) (next + 1) es
    (⟨next, .mk p name .dir, past⟩ :: r.1, r.2.1, r.2.2)

def opsEntries (p : Parent) (past : List OpId) (next : Nat) :
    List (String × Node) → List Op × List (Inode × Bytes × Content) × Nat
  | [] => ([], [], next)
  | (n, c) :: r =>
    let a := opsNode p past next n c
    let b := opsEntries p past a.2.2 r
    (a.1 ++ b.1, a.2.1 ++ b.2.1, b.2.2)
end

/-- Import a resolved root directory, inode ids from `base`. -/
def toSnap (base : Nat) (es : List (String × Node)) : Snap :=
  let r := opsEntries .root [] base es
  ⟨r.1, r.2.1⟩

/-- The live tree of a snapshot: Mochi's tree semantics. -/
def Snap.tree (s : Snap) : Tree.Tree := (Tree.run s.ops Tree.State.empty).live

open Tree in
/-- The live entries directly in `p`, among the inodes `sup`, in that order. -/
def childrenIn (t : Tree.Tree) (sup : List Inode) (p : Parent) : List (Inode × Name) :=
  sup.filterMap fun f =>
    match t f with
    | some (q, n) => if q = p then some (f, n) else none
    | none => none

/-- git's order as a `≤` for sorting. -/
def nodeLe (a b : String × Node) : Bool := !lexLt (nodeKey b) (nodeKey a)

open Tree in
/-- Read directory `p` back as a node, sorted in git's order, from each
directory's children, each inode's kind and each file's data. -/
def exportWith (children : Parent → List (Inode × Name)) (kind : Inode → Option Kind)
    (data : Inode → Option (Bytes × Content)) : Nat → Parent → Option (List (String × Node))
  | 0, _ => none
  | k + 1, p => do
    let es ← (children p).mapM fun (f, n) =>
      match kind f with
      | some .dir => (exportWith children kind data k (.inode f)).map fun es => (n, .dir es)
      -- an executable file and a symlink are files here: the node's mode comes from `data`,
      -- which in the round trip is git's own recorded mode (C27-R-modes; `Git.Export`'s
      -- fast-import stream is where a kind becomes 100755 or 120000)
      | some .file | some .exe | some .link => (data f).map fun (m, c) => (n, .file m c)
      | none => none
    some (es.mergeSort nodeLe)

/-- The export, read through Mochi's tree semantics. -/
def exportDir (s : Snap) : Nat → Tree.Parent → Option (List (String × Node)) :=
  exportWith (childrenIn s.tree (Tree.support s.ops)) (Tree.kindOf s.ops) (fun f => List.lookup f s.data)

/-! ### The same export with hash maps

`exportDir` evaluates `Tree.run` once per lookup, which is quadratic. The
export that runs materialises the tree, the children of each directory, the
kinds and the file data as hash maps, and `exportFast_eq` proves it equal. -/

instance : Hashable Tree.Parent where
  hash
    | .root => 0
    | .inode d => mixHash 1 (hash d)

open Tree in
/-- The live tree of `ops` as a map. -/
def liveMap (ops : List Op) : Std.HashMap Inode Loc :=
  ops.foldl (fun m o => match o.effect with
    | some l => m.insert o.inode l
    | none => m.erase o.inode) ∅

open Tree in
/-- Each directory's live children, in the order of `sup`. -/
def childMap (t : Std.HashMap Inode Loc) (sup : List Inode) : Std.HashMap Parent (List (Inode × Name)) :=
  sup.foldr (fun f m => match t[f]? with
    | some (q, n) => m.alter q fun o => some ((f, n) :: o.getD [])
    | none => m) ∅

open Tree in
/-- The kind each inode was made with (the first `mk` wins, as in `kindOf`). -/
def kindMap (ops : List Op) : Std.HashMap Inode Kind :=
  ops.foldr (fun o m => match o.raw with
    | .mk _ _ k => m.insert o.id k
    | _ => m) ∅

/-- File data as a map (the first entry wins, as in `lookup`). -/
def dataMap (d : List (Tree.Inode × Bytes × Content)) : Std.HashMap Tree.Inode (Bytes × Content) :=
  d.foldr (fun e m => m.insert e.1 e.2) ∅

/-- `eraseDups` in linear time. -/
def dedup (seen : Std.HashSet Nat) : List Nat → List Nat
  | [] => []
  | a :: l => if seen.contains a then dedup seen l else a :: dedup (seen.insert a) l

def exportFast (s : Snap) (k : Nat) (p : Tree.Parent) : Option (List (String × Node)) :=
  let cm := childMap (liveMap s.ops) (dedup ∅ (s.ops.map Tree.Op.inode))
  let km := kindMap s.ops
  let dm := dataMap s.data
  exportWith (fun q => cm[q]?.getD []) (fun f => km[f]?) (fun f => dm[f]?) k p

mutual
/-- At most `k` levels of directories, counting this one. -/
def Node.depthLt : Node → Nat → Prop
  | .file .., _ => True
  | .dir es, k + 1 => Entries.depthLt es k
  | .dir _, 0 => False

def Entries.depthLt : List (String × Node) → Nat → Prop
  | [], _ => True
  | (_, c) :: r, k => c.depthLt k ∧ Entries.depthLt r k
end

/-! ## The lens -/

def importTree (H : HashFn) (fetch : Bytes → Option ByteArray) (fuel : Nat) (h : Bytes) :
    Except String Snap :=
  (resolve H fetch fuel h).map (toSnap 0)

def exportTree (H : HashFn) (fuel : Nat) (s : Snap) : Option (Bytes × List (Bytes × ByteArray)) :=
  (exportFast s fuel .root).map fun es => encodeNode H (.dir es)

/-! ## Commits -/

/-- Read commit `c` and import its tree. -/
def importCommit (H : HashFn) (fetch : Bytes → Option ByteArray) (fuel : Nat) (c : Bytes) :
    Except String (Headed × Snap) := do
  let some b := fetch c | .error "missing commit object"
  let some (.commit hd) := Obj.decode H.len b | .error "not a commit object"
  let some t := hd.tree | .error "commit has no tree line"
  let s ← importTree H fetch fuel t
  pure (hd, s)

end Mochi.Git
