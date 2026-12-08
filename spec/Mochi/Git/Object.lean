import Mochi.Impl.ListEqTR
/-!
# git objects: encoding and decoding

A git object is a header `<type> <size>\0` followed by a body
(`Documentation/technical/hash-function-transition.txt`, `object-file.c`):

* blob: the bytes;
* tree: entries `<mode> <name>\0<hash>`, the hash as raw bytes;
* commit and tag: header lines, an empty line, then the message. A header
  line is `<key> <value>`; a line that starts with a space continues the
  previous value (`gpgsig`, `mergetag`).

The codec is lossless in both directions (`Codec.lean`):

* `decode (encode o) = some o` for every well-formed `o`;
* `decode b = some o → encode o = b`, so a decoded object re-encodes to the
  same bytes and hence the same hash.

Modes and names stay raw bytes here. What they mean (directory, executable,
symlink, gitlink; UTF-8 names) is decided by the import in `Import.lean`.
-/

namespace Mochi.Git

abbrev Bytes := List UInt8

/-- ASCII bytes of a string literal. -/
def ascii (s : String) : Bytes := s.toList.map (·.toNat.toUInt8)

/-- Split at the first `p`: the bytes before it and the bytes after it. -/
def splitOn? (p : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | x :: r => if x = p then some ([], r) else (splitOn? p r).map fun (a, b) => (x :: a, b)

/-! ## Decimal sizes -/

def digitByte (d : Nat) : UInt8 := (d + 48).toUInt8

/-- The decimal digits of `n`, most significant first, no leading zeros. -/
def decimal (n : Nat) : Bytes := (Nat.toDigits 10 n).map (·.toNat.toUInt8)

def parseDigits : Bytes → Option Nat
  | [] => some 0
  | d :: r =>
    if 48 ≤ d ∧ d ≤ 57 then (parseDigits r).map fun n => (d.toNat - 48) * 10 ^ r.length + n
    else none

/-- A canonical decimal: digits, at least one, no leading zero. Checked by
re-encoding, so `decimal` is a left inverse by construction. -/
def parseDecimal (b : Bytes) : Option Nat :=
  match parseDigits b with
  | some n => if decimal n = b then some n else none
  | none => none

/-! ## Trees -/

structure Entry where
  mode : Bytes
  name : Bytes
  hash : Bytes
  deriving DecidableEq, Repr

def Entry.encode (e : Entry) : Bytes := e.mode ++ [0x20] ++ e.name ++ [0] ++ e.hash

def encodeTree (es : List Entry) : Bytes := es.flatMap Entry.encode

theorem splitOn?_length {p : UInt8} {b x r : Bytes} (h : splitOn? p b = some (x, r)) :
    r.length < b.length := by
  induction b generalizing x with
  | nil => simp [splitOn?] at h
  | cons y b ih =>
    simp only [splitOn?] at h
    split at h
    · cases h; simp
    · cases e : splitOn? p b with
      | none => simp [e] at h
      | some ar =>
        rw [e] at h; cases h
        have := ih (x := ar.1) (by rw [e])
        simp; omega

/-- Decode a tree body whose hashes are `hl` bytes long. -/
def decodeTree (hl : Nat) (b : Bytes) : Option (List Entry) :=
  match b with
  | [] => some []
  | y :: b' =>
    match h₁ : splitOn? 0x20 (y :: b') with
    | none => none
    | some (mode, r) =>
      match h₂ : splitOn? 0 r with
      | none => none
      | some (name, r') =>
        if r'.length < hl then none
        else (decodeTree hl (r'.drop hl)).map (⟨mode, name, r'.take hl⟩ :: ·)
termination_by b.length
decreasing_by
  have := splitOn?_length h₁; have := splitOn?_length h₂
  simp only [List.length_drop]; omega

/-- What `decode (encode es) = some es` needs: a mode has no space, a name no
NUL, and every hash is `hl` bytes. -/
def Entry.WF (hl : Nat) (e : Entry) : Prop :=
  0x20 ∉ e.mode ∧ 0 ∉ e.name ∧ e.hash.length = hl

/-! ## Commits and tags -/

/-- Header lines (without their `\n`) and the message. -/
structure Headed where
  lines : List Bytes
  message : Bytes
  deriving DecidableEq, Repr

def Headed.encode (c : Headed) : Bytes :=
  c.lines.flatMap (· ++ [0x0a]) ++ [0x0a] ++ c.message

/-- Read header lines up to the empty line; the rest is the message. -/
def decodeHeaded (b : Bytes) : Option Headed :=
  match b with
  | [] => none
  | 0x0a :: m => some ⟨[], m⟩
  | y :: b' =>
    match h : splitOn? 0x0a (y :: b') with
    | none => none
    | some (l, r) => (decodeHeaded r).map fun c => ⟨l :: c.lines, c.message⟩
termination_by b.length
decreasing_by have := splitOn?_length h; omega

/-- A header line is nonempty and has no newline. -/
def Headed.WF (c : Headed) : Prop := ∀ l ∈ c.lines, l ≠ [] ∧ 0x0a ∉ l

/-! ### Header fields

A field is a key and a value; continuation lines (a leading space) add
`\n` and the rest of the line to the value. -/

structure Field where
  key : Bytes
  value : Bytes
  deriving DecidableEq, Repr

/-- The lines of a value: split at `\n`. -/
def splitLines : Bytes → List Bytes
  | [] => [[]]
  | x :: r =>
    if x = 0x0a then [] :: splitLines r
    else match splitLines r with
      | [] => [[x]]
      | l :: ls => (x :: l) :: ls

def Field.lines (f : Field) : List Bytes :=
  match splitLines f.value with
  | [] => []
  | v :: vs => (f.key ++ [0x20] ++ v) :: vs.map (0x20 :: ·)

def fieldsLines (fs : List Field) : List Bytes := fs.flatMap Field.lines

/-- `v`, then `\n` and each continuation line. -/
def joinLines : Bytes → List Bytes → Bytes
  | v, [] => v
  | v, c :: cs => v ++ [0x0a] ++ joinLines c cs

/-- Right to left: the continuation lines not yet attached to a field, and
the fields after them. A line may not contain a newline. -/
def linesFieldsAux : List Bytes → Option (List Bytes × List Field)
  | [] => some ([], [])
  | l :: ls => if 0x0a ∈ l then none else do
    let (conts, fs) ← linesFieldsAux ls
    match l with
    | 0x20 :: rest => some (rest :: conts, fs)
    | _ =>
      let (k, v) ← splitOn? 0x20 l
      some ([], ⟨k, joinLines v conts⟩ :: fs)

/-- Group header lines into fields; a continuation line before any field is
an error. -/
def linesFields (ls : List Bytes) : Option (List Field) := do
  let (conts, fs) ← linesFieldsAux ls
  if conts = [] then some fs else none

/-- A key is nonempty and has no space or newline. -/
def Field.WF (f : Field) : Prop := f.key ≠ [] ∧ 0x20 ∉ f.key ∧ 0x0a ∉ f.key

/-- The fields of a commit or tag, in order. -/
def Headed.fields (c : Headed) : Option (List Field) := linesFields c.lines

/-! ### Hex hashes and the commit's tree -/

def hexDigit (n : Nat) : UInt8 := if n < 10 then (48 + n).toUInt8 else (87 + n).toUInt8

/-- Lowercase hex, as in commit and tag headers. -/
def hex (h : Bytes) : Bytes := h.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

def unhexDigit (c : UInt8) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c.toNat - 87)
  else none

def unhex : Bytes → Option Bytes
  | [] => some []
  | a :: b :: r => do
    let x ← unhexDigit a
    let y ← unhexDigit b
    let t ← unhex r
    some ((x * 16 + y).toUInt8 :: t)
  | _ => none

/-- The hash after `<key> ` on a header line. -/
def hashField (key : String) (l : Bytes) : Option Bytes :=
  if (ascii key ++ [0x20]).isPrefixOf l then unhex (l.drop (key.length + 1)) else none

/-- A commit's tree: its first line must be `tree <hex>`. -/
def Headed.tree (c : Headed) : Option Bytes :=
  match c.lines with
  | l :: _ => hashField "tree" l
  | [] => none

/-- Leading `parent <hex>` lines. -/
def parentLines : List Bytes → List Bytes
  | l :: ls => match hashField "parent" l with
    | some h => h :: parentLines ls
    | none => []
  | [] => []

/-- A commit's parents: the `parent <hex>` lines right after the tree. -/
def Headed.parents (c : Headed) : List Bytes := parentLines (c.lines.drop 1)

/-! ## Objects -/

inductive ObjType
  | blob
  | tree
  | commit
  | tag
  deriving DecidableEq, Repr

def ObjType.name : ObjType → Bytes
  | .blob => ascii "blob"
  | .tree => ascii "tree"
  | .commit => ascii "commit"
  | .tag => ascii "tag"

def ObjType.ofName (b : Bytes) : Option ObjType :=
  if b = ascii "blob" then some .blob
  else if b = ascii "tree" then some .tree
  else if b = ascii "commit" then some .commit
  else if b = ascii "tag" then some .tag
  else none

inductive Obj
  | blob (data : ByteArray)
  | tree (es : List Entry)
  | commit (c : Headed)
  | tag (t : Headed)
  deriving DecidableEq

def Obj.type : Obj → ObjType
  | .blob _ => .blob
  | .tree _ => .tree
  | .commit _ => .commit
  | .tag _ => .tag

/-- The header of an object of type `t` whose body is `n` bytes. -/
def header (t : ObjType) (n : Nat) : Bytes := t.name ++ [0x20] ++ decimal n ++ [0]

/-- The body of a non-blob object. -/
def Obj.body : Obj → Bytes
  | .blob d => d.data.toList
  | .tree es => encodeTree es
  | .commit c => c.encode
  | .tag t => t.encode

/-- The object's bytes, the input of its hash. -/
def Obj.encode : Obj → ByteArray
  | .blob d => (header .blob d.size).toByteArray ++ d
  | o => (header o.type o.body.length ++ o.body).toByteArray

/-- The longest header we accept: `commit ` plus 24 digits plus NUL. -/
def maxHeader : Nat := 32

/-- Decode an object whose hashes are `hl` bytes long. -/
def Obj.decode (hl : Nat) (b : ByteArray) : Option Obj := do
  let (t, r) ← splitOn? 0x20 (b.extract 0 maxHeader).data.toList
  let (n, _) ← splitOn? 0 r
  let ty ← ObjType.ofName t
  let size ← parseDecimal n
  let k := t.length + n.length + 2
  if b.size ≠ k + size ∨ 10 ^ 20 ≤ size then none
  let body := b.extract k b.size
  match ty with
  | .blob => some (.blob body)
  | .tree => (decodeTree hl body.data.toList).map .tree
  | .commit => (decodeHeaded body.data.toList).map .commit
  | .tag => (decodeHeaded body.data.toList).map .tag

/-- What `decode (encode o) = some o` needs: the header fits in
`maxHeader` bytes, and the body is well formed. -/
def Obj.WF (hl : Nat) (o : Obj) : Prop :=
  o.body.length < 10 ^ 20 ∧
  match o with
  | .blob _ => True
  | .tree es => ∀ e ∈ es, e.WF hl
  | .commit c => c.WF
  | .tag t => t.WF

end Mochi.Git
