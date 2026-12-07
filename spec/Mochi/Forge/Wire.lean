import Mochi.Forge.Json
import Mochi.Forge.Repo

/-!
# Forge answers on the wire

`Answer` is everything a forge query returns, self-contained: blame hunks
carry their line texts, paths are lists of components. `encode` prints an
answer as one JSON object (`Json.J.enc`); `decode` reads it back.

`decode_encode`: `decode (encode a) = some a`. A client that parses what
`mochi forge` prints recovers exactly the typed answer the proved queries
computed: the encoding loses nothing and adds nothing.

The JSON shapes (one per answer):

* `{"changes":[{"id":N,"deps":[N..],"writes":[[S..]..],"agent":S,"intent":S,"landed":B}..]}`
* `{"files":null}` (the tree is conflicted) or
  `{"files":[{"inode":N,"path":[S..],"clean":B}..]}`
* `{"conflicts":[{"inode":N,"path":null|[S..]}..]}`
* `{"path":S,"inode":N,"hunks":null|[{"change":N,"agent":S,"intent":S,"lines":[{"id":N,"text":S}..]}..]}`
  (`hunks` is `null` when the file is conflicted)
* `{"noFile":S}`
-/

namespace Mochi.Forge.Wire

open Mochi.Forge.Json Mochi.Forge.Repo

structure LineOut where
  id : Nat
  text : String
  deriving Repr, DecidableEq

structure HunkOut where
  change : Nat
  agent : String
  intent : String
  lines : List LineOut
  deriving Repr, DecidableEq

/-- A live file: inode, path, and whether it is clean. -/
structure FileInfo where
  inode : Nat
  path : List String
  clean : Bool
  deriving Repr, DecidableEq

inductive Answer where
  | changes (cs : List ChangeInfo)
  /-- `none`: the tree itself is conflicted. -/
  | files (fs : Option (List FileInfo))
  /-- Conflicted file inodes, with their paths when the tree names them. -/
  | conflicts (fs : List (Nat × Option (List String)))
  /-- `none`: the file is conflicted. -/
  | blame (path : String) (inode : Nat) (hunks : Option (List HunkOut))
  | noFile (path : String)
  /-- Everything the viewer shows, in one load: changes, files, conflicts, and
  the blame of every live file (path, inode, hunks). -/
  | bundle (cs : List ChangeInfo) (fs : Option (List FileInfo)) (cf : List (Nat × Option (List String)))
      (bs : List (String × Nat × Option (List HunkOut)))
  deriving Repr, DecidableEq

/-! ## To JSON -/

def strsJ (p : List String) : J := .arr (p.map .str)

def optJ {α} (f : α → J) : Option α → J
  | none => .null
  | some a => f a

def changeJ (c : ChangeInfo) : J :=
  .obj [("id", .num c.id), ("deps", .arr (c.deps.map .num)), ("writes", .arr (c.writes.map strsJ)),
    ("agent", .str c.agent), ("intent", .str c.intent), ("landed", .bool c.landed)]

def fileJ (f : FileInfo) : J :=
  .obj [("inode", .num f.inode), ("path", strsJ f.path), ("clean", .bool f.clean)]

def conflictJ (x : Nat × Option (List String)) : J :=
  .obj [("inode", .num x.1), ("path", optJ strsJ x.2)]

def lineJ (l : LineOut) : J := .obj [("id", .num l.id), ("text", .str l.text)]

def hunkJ (h : HunkOut) : J :=
  .obj [("change", .num h.change), ("agent", .str h.agent), ("intent", .str h.intent),
    ("lines", .arr (h.lines.map lineJ))]

def blameJ (b : String × Nat × Option (List HunkOut)) : J :=
  .obj [("path", .str b.1), ("inode", .num b.2.1), ("hunks", optJ (fun hs => .arr (hs.map hunkJ)) b.2.2)]

def toJ : Answer → J
  | .changes cs => .obj [("changes", .arr (cs.map changeJ))]
  | .files fs => .obj [("files", optJ (fun fs => .arr (fs.map fileJ)) fs)]
  | .conflicts fs => .obj [("conflicts", .arr (fs.map conflictJ))]
  | .blame q f hs => .obj [("path", .str q), ("inode", .num f),
      ("hunks", optJ (fun hs => .arr (hs.map hunkJ)) hs)]
  | .noFile q => .obj [("noFile", .str q)]
  | .bundle cs fs cf bs => .obj [("changes", .arr (cs.map changeJ)),
      ("files", optJ (fun fs => .arr (fs.map fileJ)) fs), ("conflicts", .arr (cf.map conflictJ)),
      ("blames", .arr (bs.map blameJ))]

/-! ## From JSON -/

def natOf : J → Option Nat
  | .num n => some n
  | _ => none

def strOf : J → Option String
  | .str s => some s
  | _ => none

def boolOf : J → Option Bool
  | .bool b => some b
  | _ => none

def arrOf {α} (f : J → Option α) : J → Option (List α)
  | .arr xs => xs.mapM f
  | _ => none

def optOf {α} (f : J → Option α) : J → Option (Option α)
  | .null => some none
  | j => (f j).map some

def strsOf : J → Option (List String) := arrOf strOf

def changeOf : J → Option ChangeInfo
  | .obj [("id", i), ("deps", ds), ("writes", ws), ("agent", a), ("intent", t), ("landed", l)] => do
    pure ⟨← natOf i, ← arrOf natOf ds, ← arrOf strsOf ws, ← strOf a, ← strOf t, ← boolOf l⟩
  | _ => none

def fileOf : J → Option FileInfo
  | .obj [("inode", i), ("path", p), ("clean", c)] => do pure ⟨← natOf i, ← strsOf p, ← boolOf c⟩
  | _ => none

def conflictOf : J → Option (Nat × Option (List String))
  | .obj [("inode", i), ("path", p)] => do pure (← natOf i, ← optOf strsOf p)
  | _ => none

def lineOf : J → Option LineOut
  | .obj [("id", i), ("text", t)] => do pure ⟨← natOf i, ← strOf t⟩
  | _ => none

def hunkOf : J → Option HunkOut
  | .obj [("change", c), ("agent", a), ("intent", t), ("lines", ls)] => do
    pure ⟨← natOf c, ← strOf a, ← strOf t, ← arrOf lineOf ls⟩
  | _ => none

def blameOf : J → Option (String × Nat × Option (List HunkOut))
  | .obj [("path", q), ("inode", f), ("hunks", hs)] => do
    pure (← strOf q, ← natOf f, ← optOf (arrOf hunkOf) hs)
  | _ => none

def ofJ : J → Option Answer
  | .obj [("changes", cs)] => (arrOf changeOf cs).map .changes
  | .obj [("files", fs)] => (optOf (arrOf fileOf) fs).map .files
  | .obj [("conflicts", fs)] => (arrOf conflictOf fs).map .conflicts
  | .obj [("path", q), ("inode", f), ("hunks", hs)] => do
    pure (.blame (← strOf q) (← natOf f) (← optOf (arrOf hunkOf) hs))
  | .obj [("noFile", q)] => (strOf q).map .noFile
  | .obj [("changes", cs), ("files", fs), ("conflicts", cf), ("blames", bs)] => do
    pure (.bundle (← arrOf changeOf cs) (← optOf (arrOf fileOf) fs) (← arrOf conflictOf cf) (← arrOf blameOf bs))
  | _ => none

/-! ## Encode and decode -/

def encode (a : Answer) : String := String.ofList (toJ a).enc

def decode (s : String) : Option Answer := (parse s.toList).bind ofJ

/-! ## Specifications -/

theorem arrOf_map {α} {f : J → Option α} {g : α → J} :
    ∀ (xs : List α), (∀ x ∈ xs, f (g x) = some x) → arrOf f (.arr (xs.map g)) = some xs
  | [], _ => rfl
  | x :: xs, h => by
    have ih := arrOf_map xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [arrOf] at ih ⊢
    simp [List.mapM_cons, h x (List.mem_cons_self ..), ih]

theorem strsOf_arr (p : List String) : strsOf (.arr (p.map .str)) = some p :=
  arrOf_map (f := strOf) (g := J.str) p (fun _ _ => rfl)

theorem strsOf_strsJ (p : List String) : strsOf (strsJ p) = some p := strsOf_arr p

theorem changeOf_changeJ (c : ChangeInfo) : changeOf (changeJ c) = some c := by
  simp [changeOf, changeJ, natOf, strOf, boolOf, arrOf_map (f := natOf) (g := J.num) c.deps (fun _ _ => rfl),
    arrOf_map c.writes (fun p _ => strsOf_strsJ p)]

theorem fileOf_fileJ (f : FileInfo) : fileOf (fileJ f) = some f := by
  simp [fileOf, fileJ, natOf, boolOf, strsOf_strsJ]

theorem conflictOf_conflictJ (x : Nat × Option (List String)) : conflictOf (conflictJ x) = some x := by
  obtain ⟨i, p⟩ := x
  cases p with
  | none => simp [conflictOf, conflictJ, natOf, optOf, optJ]
  | some p => simp [conflictOf, conflictJ, natOf, optOf, optJ, strsJ, strsOf_arr]

theorem lineOf_lineJ (l : LineOut) : lineOf (lineJ l) = some l := by
  simp [lineOf, lineJ, natOf, strOf]

theorem hunkOf_hunkJ (h : HunkOut) : hunkOf (hunkJ h) = some h := by
  simp [hunkOf, hunkJ, natOf, strOf, arrOf_map h.lines (fun l _ => lineOf_lineJ l)]


theorem blameOf_blameJ (b : String × Nat × Option (List HunkOut)) : blameOf (blameJ b) = some b := by
  obtain ⟨q, f, hs⟩ := b
  cases hs with
  | none => simp [blameJ, blameOf, optOf, optJ, strOf, natOf]
  | some hs => simp [blameJ, blameOf, optOf, optJ, strOf, natOf, arrOf_map hs (fun h _ => hunkOf_hunkJ h)]

theorem ofJ_toJ (a : Answer) : ofJ (toJ a) = some a := by
  cases a with
  | changes cs => simp [toJ, ofJ, arrOf_map cs (fun c _ => changeOf_changeJ c)]
  | files fs =>
    cases fs with
    | none => simp [toJ, ofJ, optOf, optJ]
    | some fs => simp [toJ, ofJ, optOf, optJ, arrOf_map fs (fun f _ => fileOf_fileJ f)]
  | conflicts fs => simp [toJ, ofJ, arrOf_map fs (fun x _ => conflictOf_conflictJ x)]
  | blame q f hs =>
    cases hs with
    | none => simp [toJ, ofJ, optOf, optJ, strOf, natOf]
    | some hs => simp [toJ, ofJ, optOf, optJ, strOf, natOf, arrOf_map hs (fun h _ => hunkOf_hunkJ h)]
  | noFile q => simp [toJ, ofJ, strOf]
  | bundle cs fs cf bs =>
    have h1 := arrOf_map cs (fun c _ => changeOf_changeJ c)
    have h3 := arrOf_map cf (fun x _ => conflictOf_conflictJ x)
    have h4 := arrOf_map bs (fun b _ => blameOf_blameJ b)
    cases fs with
    | none => simp [toJ, ofJ, optOf, optJ, h1, h3, h4]
    | some fs => simp [toJ, ofJ, optOf, optJ, h1, h3, h4, arrOf_map fs (fun f _ => fileOf_fileJ f)]
theorem decode_encode (a : Answer) : decode (encode a) = some a := by
  simp [decode, encode, String.toList_ofList, parse_enc, ofJ_toJ]
end Mochi.Forge.Wire

namespace Mochi.Forge.Wire
-- Brute-force evidence for `decode_encode`.
def sampleAnswers : List Answer :=
  [.changes [], .changes [⟨1, [], [[], ["f", "1"]], "alice", "p\"1", true⟩,
     ⟨22, [1, 3], [], "", "\n", false⟩],
   .files none, .files (some []), .files (some [⟨1, ["a", "b.txt"], true⟩, ⟨7, [], false⟩]),
   .conflicts [], .conflicts [(3, none), (4, some ["x"])],
   .blame "x.txt" 1 none, .blame "" 0 (some []),
   .blame "a/b" 9 (some [⟨2, "bob", "fix", [⟨5, "let x := \"}\""⟩, ⟨6, ""⟩]⟩, ⟨3, "", "", []⟩]),
   .noFile "nope\\",
   .bundle [] none [] [], .bundle [⟨1, [], [], "a", "", true⟩] (some [⟨1, ["a"], true⟩]) [(2, some ["b"])]
     [("a", 1, none), ("b", 2, some [⟨1, "a", "", [⟨3, "x"⟩]⟩])]]
#guard sampleAnswers.all fun a => decode (encode a) == some a
end Mochi.Forge.Wire
