import Mochi.Impl.WorkspaceDefs

/-!
# Declarations in Lean files, syntactically

The declaration extractor C9 indexes. It is a definition, not an
approximation of one: these functions *are* what "declaration", "token" and
"`sorry`" mean for search, and every index query is proved against them
(`Search/Spec.lean`, `Search/Proof.lean`). It reads text only (no
elaboration), so it is a function of content (D1/G7) that any agent can
recompute. The elaborated facts of `Spec/Facts.lean` (`lean4export`) are a
later refinement.

* **Comments and strings.** `scan` removes `--` line comments, nested
  `/- -/` block comments (doc comments included) and string literals, line
  by line, carrying the block-comment depth across lines.
* **Tokens.** A token is a maximal run of identifier bytes: ASCII letters,
  digits, `_ ' . ! ?`, and UTF-8 sequences other than the punctuation and
  operator blocks (`isSepLead`), so `h₁`, `α` and `ℕ` are identifier
  characters and `⟨`, `→`, `∀`, `·`, `▸` are not. A token is split at `.`
  into components; numbers are dropped.
* **Commands.** A command starts on a line whose first byte is not blank
  (after comment removal) and whose first word is a command word. A
  declaration is a command whose keyword (after attributes and modifiers) is
  in `declKeywords` and which has a name. It extends to the next command; a
  run of comment-only or blank lines right before a declaration (its doc
  comment) belongs to that declaration.
* **Names.** `namespace X` pushes `X`'s components, `section` pushes
  nothing, `end` pops (and restores the opens); a declared name is qualified
  by the stack unless it starts with `_root_`. `open A B` adds `A` and `B` to
  the opens until the enclosing `end`.
* **Scopes.** As in Lean's name resolution, a token `t` written in a
  declaration can name `p ++ t` for `p` a prefix of its namespace, a prefix
  of its own name's namespace, or such a prefix followed by an opened
  namespace (`scopes`). Dot notation on terms (`h.trans`) is not resolved.
-/

namespace Mochi.Search

open Mochi.Impl

abbrev Bytes := List UInt8

/-- A qualified name, as components: `Mochi.Impl.load` is `["Mochi", "Impl", "load"]`. -/
abbrev Name := List String

/-! ## Comments and strings -/

/-- One line, from block-comment depth `d` and string mode `s`: the code bytes
(comments and strings become one space) and the depth at the end of the line.
A string does not continue past the end of its line. -/
def scan : Nat → Bool → Bytes → Bytes × Nat
  | d, _, [] => ([], d)
  | 0, true, 92 :: _ :: r => scan 0 true r
  | 0, true, 34 :: r => let (b, d) := scan 0 false r; (32 :: b, d)
  | 0, true, _ :: r => scan 0 true r
  | 0, false, 45 :: 45 :: _ => ([], 0)
  | 0, false, 47 :: 45 :: r => let (b, d) := scan 1 false r; (32 :: b, d)
  | 0, false, 34 :: r => scan 0 true r
  | 0, false, c :: r => let (b, d) := scan 0 false r; (c :: b, d)
  | d + 1, _, 47 :: 45 :: r => scan (d + 2) false r
  | d + 1, _, 45 :: 47 :: r => let (b, d') := scan d false r; (32 :: b, d')
  | d + 1, _, _ :: r => scan (d + 1) false r

/-! ## Tokens -/

def isAsciiIdent (c : UInt8) : Bool :=
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) ||
    c == 95 || c == 39 || c == 46 || c == 33 || c == 63

/-- UTF-8 sequences that separate tokens: U+0080–00BF (`¬`, `·`, `¹`, …),
general punctuation and super/subscript signs U+2000–207F, arrows and
mathematical operators U+2190–23FF, geometric shapes U+2500–25FF (`▸`) and
the brackets block U+27C0–27FF (`⟨⟩`). Subscript digits (U+2080–209F) and
letterlike symbols (`ℕ`) are identifier characters. -/
def isSepLead : Bytes → Bool
  | 0xC2 :: _ => true
  | 0xE2 :: b :: _ => b == 0x80 || b == 0x81 || (0x86 ≤ b && b ≤ 0x8F) || b == 0x94 ||
      b == 0x95 || b == 0x96 || b == 0x97 || b == 0x9F
  | _ => false

/-- The byte length of the UTF-8 sequence starting with `c` (1 for ASCII or a
stray continuation byte). -/
def seqLen (c : UInt8) : Nat :=
  if c < 0xC0 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4

/-- Split code bytes into raw tokens (each reversed while being built). -/
def rawTokens : Bytes → Bytes → List Bytes
  | acc, [] => if acc.isEmpty then [] else [acc.reverse]
  | acc, c :: r =>
    let flush := if acc.isEmpty then [] else [acc.reverse]
    if c < 0x80 then
      if isAsciiIdent c then rawTokens (c :: acc) r else flush ++ rawTokens [] r
    else if isSepLead (c :: r) then
      flush ++ rawTokens [] (r.drop (seqLen c - 1))
    else rawTokens (c :: acc) r
termination_by _ l => l.length
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.length_drop_le (seqLen c - 1) r; omega)

def decode (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""

/-- A token's components (split at `.`, empty components dropped). -/
def components (b : Bytes) : Name :=
  ((b.splitOn 46).filter (!·.isEmpty)).map decode

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- The identifier tokens of some code, as names. Numbers are not tokens. -/
def tokens (code : Bytes) : List Name :=
  (rawTokens [] code).filterMap fun t => match t with
    | c :: _ => if isDigit c then none else
      let n := components t
      if n.isEmpty then none else some n
    | [] => none

/-! ## Commands and declarations -/

def isBlank (c : UInt8) : Bool := c == 32 || c == 9 || c == 13

/-- Words separated by blanks. -/
def words (b : Bytes) : List Bytes := (b.splitOn 32).filter (!·.isEmpty) |>.flatMap fun w =>
  (w.splitOn 9).filter (!·.isEmpty)

def declKeywords : List String :=
  ["def", "theorem", "lemma", "abbrev", "structure", "inductive", "class", "instance",
    "axiom", "opaque"]

def modifiers : List String :=
  ["private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local"]

/-- First words that start a command other than a declaration. -/
def otherCommands : List String :=
  ["namespace", "section", "end", "open", "variable", "universe", "set_option", "attribute",
    "example", "mutual", "export", "macro", "macro_rules", "syntax", "notation", "infix",
    "infixl", "infixr", "prefix", "postfix", "elab", "deriving", "import", "initialize",
    "omit", "include"]

/-- Drop leading attribute words (`@[simp]`, `@[simp, grind]`); `inAttr`: inside one. -/
def dropAttrs : Bool → List Bytes → List Bytes
  | _, [] => []
  | false, w :: ws =>
    if w.take 2 = [64, 91] then dropAttrs (w.getLast? != some 93) ws else w :: ws
  | true, w :: ws => dropAttrs (w.getLast? != some 93) ws

/-- What a command line is. -/
inductive Cmd where
  /-- A named declaration: keyword and the name as written. -/
  | decl (kw : String) (name : Name)
  | nsOpen (n : Name)
  | secOpen
  | close
  /-- `open A B`: the namespaces opened. -/
  | opens (ns : List Name)
  /-- Any other command (an `example`, an anonymous `instance`, `open`, …). -/
  | other
  deriving DecidableEq, Repr

/-- The word starts with an identifier byte (so `(x` or `[Foo]` is not a name). -/
def isIdentStart (w : Bytes) : Bool :=
  match w with
  | c :: _ => if c < 0x80 then isAsciiIdent c && c != 46 else !isSepLead w
  | [] => false

/-- The identifier prefix of a word (`foo:` is `foo`, `bar{α}` is `bar`). -/
def identPrefix (w : Bytes) : Bytes := (rawTokens [] w).head?.getD []

/-- Classify a line's code. `none`: not a command (a continuation, or blank). -/
def classify (code : Bytes) : Option Cmd :=
  match code with
  | [] => none
  | c :: _ =>
    if isBlank c then none else
    match dropAttrs false (words code) with
    | [] => if c == 64 then some .other else none
    | w :: ws =>
      let ws' := (w :: ws).dropWhile fun w => modifiers.contains (decode w)
      match ws' with
      | [] => some .other
      | k :: rest =>
        let kw := decode k
        if kw = "namespace" then some (.nsOpen (components ((rest.head?).getD [])))
        else if kw = "section" then some .secOpen
        else if kw = "end" then some .close
        else if kw = "open" then
          some (.opens ((rest.takeWhile fun w => isIdentStart w && decode w != "in" &&
            decode w != "hiding" && decode w != "renaming").map (components ∘ identPrefix)))
        else if declKeywords.contains kw then
          let rest := if kw = "class" && rest.head?.map decode = some "inductive" then rest.drop 1 else rest
          match rest with
          | n :: _ =>
            let nm := components (identPrefix n)
            if !isIdentStart n || nm.isEmpty then some .other else some (.decl kw nm)
          | [] => some .other
        else if (w :: ws) != ws' then some .other
        else if otherCommands.contains kw || c == 35 then some .other
        else none

/-- A declaration found in a file. -/
structure Decl where
  /-- Qualified name. -/
  name : Name
  kind : String
  path : List String
  /-- 1-based line number of its first line (doc comment included). -/
  line : Nat
  /-- The line ids of its lines, in file order. -/
  ids : List Nat
  /-- Identifier tokens of its code, in order. -/
  toks : List Name
  /-- The namespace it is declared in. -/
  ns : Name
  /-- The namespaces opened where it is declared. -/
  opens : List Name
  deriving DecidableEq, Repr

/-- Extraction state while walking a file. -/
structure PState where
  depth : Nat := 0
  /-- Open scopes, innermost first: the namespace components each pushed, and
  the opens to restore at its `end`. -/
  stack : List (Name × List Name) := []
  opens : List Name := []
  /-- The declaration being read (newest first fields reversed at close). -/
  cur : Option Decl := none
  /-- Blank or comment-only lines since the last code line, newest first:
  (line number, id, whether the line is blank as text). -/
  pend : List (Nat × Nat × Bool) := []
  out : List Decl := []

def PState.ns (s : PState) : Name := (s.stack.reverse.map (·.1)).flatten

def qualify (ns : Name) (n : Name) : Name :=
  match n with
  | "_root_" :: m => m
  | _ => ns ++ n

def PState.flush (s : PState) : PState :=
  match s.cur with
  | none => { s with pend := [] }
  | some d =>
    let d' : Decl := { d with ids := d.ids.reverse, toks := d.toks.reverse }
    { s with cur := none, pend := [], out := d' :: s.out }

/-- Read one line `(number, id, text)`. -/
def PState.step (path : List String) (s : PState) (ln : Nat × Nat × Bytes) : PState :=
  let (no, id, text) := ln
  let (code, depth) := scan s.depth false text
  let s := { s with depth }
  match classify code with
  | some (.decl kw n) =>
    -- the doc comment, without the blank lines before it
    let pend := s.pend.reverse.dropWhile (·.2.2)
    let s := s.flush
    { s with cur := some ⟨qualify s.ns n, kw, path, (pend.head?.map (·.1)).getD no,
        id :: (pend.map (·.2.1)).reverse, (tokens code).reverse, s.ns, s.opens⟩ }
  | some .other => { (s.flush) with pend := [] }
  | some (.nsOpen n) => { (s.flush) with stack := (n, s.opens) :: s.stack }
  | some .secOpen => { (s.flush) with stack := ([], s.opens) :: s.stack }
  | some .close => match s.stack with
    | (_, os) :: st => { (s.flush) with stack := st, opens := os }
    | [] => s.flush
  | some (.opens os) => { (s.flush) with opens := s.opens ++ os }
  | none =>
    if (code.all isBlank) then { s with pend := (no, id, text.all isBlank) :: s.pend }
    else match s.cur with
      | none => { s with pend := [] }
      | some d => { s with pend := [], cur := some { d with
          ids := id :: (s.pend.map (·.2.1) ++ d.ids), toks := (tokens code).reverse ++ d.toks } }

/-- The declarations of one file, given its lines as (line id, text). -/
def fileDecls (path : List String) (lines : List (Nat × Bytes)) : List Decl :=
  let numbered := (List.range lines.length).zip lines |>.map fun (i, (id, t)) => (i + 1, id, t)
  (numbered.foldl (PState.step path) {}).flush.out.reverse

/-- The prefixes of a name, shortest first (`[]` included). -/
def prefixes (n : Name) : List Name := (List.range (n.length + 1)).map n.take

/-- The namespaces a token written in `d` is resolved in. -/
def Decl.scopes (d : Decl) : List Name :=
  let ps := prefixes d.ns ++ prefixes d.name.dropLast
  ps ++ d.opens.flatMap fun o => ps.map (· ++ o)

def isLeanPath (p : List String) : Bool := (p.getLast?.getD "").endsWith ".lean"

end Mochi.Search
