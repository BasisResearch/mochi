import Mochi.Forge.Json
import Mochi.Forge.Views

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
* `{"dir":S,"entries":null|[{"name":S,"dir":B,"inode":null|N,"clean":B}..]}`
  (`entries` is `null` when the tree itself is conflicted)
* `{"history":S,"changes":[change..]}`
* `{"change":N,"info":null|change,"edits":[{"key":[S..],"path":null|[S..],"tree":B,
   "ins":[line..],"del":[line..]}..]}`
* `{"search":S,"paths":[{"inode":N,"path":[S..]}..],
   "lines":[{"inode":N,"path":[S..],"line":N,"text":S,"change":N}..]}`
-/

namespace Mochi.Forge.Wire

open Mochi.Forge.Json Mochi.Forge.Repo Mochi.Forge.Views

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

/-- **One tree op of a change, in words** (C31-R-empty-duplicate-landing). A change whose
only edits are tree ops -- a mode change, a rename, a creation -- used to render as the bare
line `--- (tree)` in both `mochi show` and its JSON, because neither renderer ever showed a
tree edit's ops and a tree edit carries no `ins` or `del`. A real mode change was therefore
indistinguishable from an empty change, which is what made two agents read the file-modes
change a landing adds as an empty duplicate of it.

`text` is the line both renderers print, so the text and the JSON cannot drift apart; `kind`
and `path` are there for a reader that wants the parts. -/
structure OpOut where
  text : String
  kind : String
  path : String
  deriving Repr, DecidableEq

/-- What a change did at one key, with the texts of the lines it inserted and
of the lines it deleted. -/
structure EditOut where
  key : List String
  path : Option (List String)
  tree : Bool
  ins : List LineOut
  del : List LineOut
  /-- The tree ops of this edit, empty for a file's lines. -/
  ops : List OpOut
  deriving Repr, DecidableEq

/-- A search hit: the line, its text, and the change that inserted it. -/
structure HitOut where
  inode : Nat
  path : List String
  line : Nat
  text : String
  change : Nat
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
  /-- One directory's entries; `none`: the tree itself is conflicted. -/
  | tree (dir : String) (entries : Option (List Entry))
  /-- The landed changes that wrote a file at or under a path. -/
  | history (path : String) (cs : List ChangeInfo)
  /-- One change: its row, and what it edited at each key it wrote.
  `info` is `none` when no change has that id. -/
  | change (id : Nat) (info : Option ChangeInfo) (edits : List EditOut)
  /-- Search: the live paths containing the needle, and the lines containing
  it with their attribution. -/
  | search (needle : String) (paths : List (Nat × List String)) (lines : List HitOut)
  /-- Every directory's and every live file's history, as change ids. -/
  | histories (hs : List (List String × List Nat))
  /-- A file's bytes; `none` when it is conflicted or a line has no text. -/
  | raw (path : String) (bytes : Option (List Nat))
  /-- Every live file's bytes, in one load. -/
  | raws (fs : List (List String × Option (List Nat)))
  /-- Everything the viewer shows, in one load: changes, files, conflicts, the
  blame of every live file (path, inode, hunks), and every directory's
  entries. -/
  | bundle (cs : List ChangeInfo) (fs : Option (List FileInfo)) (cf : List (Nat × Option (List String)))
      (bs : List (String × Nat × Option (List HunkOut))) (ds : List (String × Option (List Entry)))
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

def entryJ (e : Entry) : J :=
  .obj [("name", .str e.name), ("dir", .bool e.dir), ("inode", optJ J.num e.inode),
    ("clean", .bool e.clean)]

def entriesJ (es : Option (List Entry)) : J := optJ (fun es => .arr (es.map entryJ)) es

def dirJ (d : String × Option (List Entry)) : J :=
  .obj [("dir", .str d.1), ("entries", entriesJ d.2)]

def opJ (o : OpOut) : J :=
  .obj [("text", .str o.text), ("kind", .str o.kind), ("path", .str o.path)]

def editJ (e : EditOut) : J :=
  .obj [("key", strsJ e.key), ("path", optJ strsJ e.path), ("tree", .bool e.tree),
    ("ins", .arr (e.ins.map lineJ)), ("del", .arr (e.del.map lineJ)),
    ("ops", .arr (e.ops.map opJ))]

def fileRefJ (x : Nat × List String) : J := .obj [("inode", .num x.1), ("path", strsJ x.2)]

def hitJ (h : HitOut) : J :=
  .obj [("inode", .num h.inode), ("path", strsJ h.path), ("line", .num h.line),
    ("text", .str h.text), ("change", .num h.change)]

def natsJ (b : List Nat) : J := .arr (b.map J.num)

def rawJ (x : List String × Option (List Nat)) : J :=
  .obj [("path", strsJ x.1), ("raw", optJ natsJ x.2)]

def histJ (h : List String × List Nat) : J :=
  .obj [("path", strsJ h.1), ("changes", .arr (h.2.map J.num))]

def blameJ (b : String × Nat × Option (List HunkOut)) : J :=
  .obj [("path", .str b.1), ("inode", .num b.2.1), ("hunks", optJ (fun hs => .arr (hs.map hunkJ)) b.2.2)]

def toJ : Answer → J
  | .changes cs => .obj [("changes", .arr (cs.map changeJ))]
  | .files fs => .obj [("files", optJ (fun fs => .arr (fs.map fileJ)) fs)]
  | .conflicts fs => .obj [("conflicts", .arr (fs.map conflictJ))]
  | .blame q f hs => .obj [("path", .str q), ("inode", .num f),
      ("hunks", optJ (fun hs => .arr (hs.map hunkJ)) hs)]
  | .noFile q => .obj [("noFile", .str q)]
  | .tree d es => .obj [("dir", .str d), ("entries", entriesJ es)]
  | .history q cs => .obj [("history", .str q), ("changes", .arr (cs.map changeJ))]
  | .change i info es => .obj [("change", .num i), ("info", optJ changeJ info),
      ("edits", .arr (es.map editJ))]
  | .search n ps ls => .obj [("search", .str n), ("paths", .arr (ps.map fileRefJ)),
      ("lines", .arr (ls.map hitJ))]
  | .histories hs => .obj [("histories", .arr (hs.map histJ))]
  | .raw q b => .obj [("path", .str q), ("raw", optJ natsJ b)]
  | .raws fs => .obj [("raws", .arr (fs.map rawJ))]
  | .bundle cs fs cf bs ds => .obj [("changes", .arr (cs.map changeJ)),
      ("files", optJ (fun fs => .arr (fs.map fileJ)) fs), ("conflicts", .arr (cf.map conflictJ)),
      ("blames", .arr (bs.map blameJ)), ("dirs", .arr (ds.map dirJ))]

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

def entryOut : J → Option Entry
  | .obj [("name", n), ("dir", d), ("inode", i), ("clean", c)] => do
    pure ⟨← strOf n, ← boolOf d, ← optOf natOf i, ← boolOf c⟩
  | _ => none

def entriesOf : J → Option (Option (List Entry)) := optOf (arrOf entryOut)

def dirOf : J → Option (String × Option (List Entry))
  | .obj [("dir", d), ("entries", es)] => do pure (← strOf d, ← entriesOf es)
  | _ => none

def opOf : J → Option OpOut
  | .obj [("text", t), ("kind", k), ("path", p)] => do pure ⟨← strOf t, ← strOf k, ← strOf p⟩
  | _ => none

def editOf : J → Option EditOut
  | .obj [("key", k), ("path", p), ("tree", t), ("ins", i), ("del", d), ("ops", o)] => do
    pure ⟨← strsOf k, ← optOf strsOf p, ← boolOf t, ← arrOf lineOf i, ← arrOf lineOf d,
      ← arrOf opOf o⟩
  | _ => none

def fileRefOf : J → Option (Nat × List String)
  | .obj [("inode", i), ("path", p)] => do pure (← natOf i, ← strsOf p)
  | _ => none

def hitOf : J → Option HitOut
  | .obj [("inode", i), ("path", p), ("line", l), ("text", t), ("change", c)] => do
    pure ⟨← natOf i, ← strsOf p, ← natOf l, ← strOf t, ← natOf c⟩
  | _ => none

def natsOf : J → Option (List Nat) := arrOf natOf

def rawFileOf : J → Option (List String × Option (List Nat))
  | .obj [("path", p), ("raw", b)] => do pure (← strsOf p, ← optOf natsOf b)
  | _ => none

def histOf : J → Option (List String × List Nat)
  | .obj [("path", p), ("changes", cs)] => do pure (← strsOf p, ← arrOf natOf cs)
  | _ => none

def ofJ : J → Option Answer
  | .obj [("changes", cs)] => (arrOf changeOf cs).map .changes
  | .obj [("files", fs)] => (optOf (arrOf fileOf) fs).map .files
  | .obj [("conflicts", fs)] => (arrOf conflictOf fs).map .conflicts
  | .obj [("path", q), ("inode", f), ("hunks", hs)] => do
    pure (.blame (← strOf q) (← natOf f) (← optOf (arrOf hunkOf) hs))
  | .obj [("noFile", q)] => (strOf q).map .noFile
  | .obj [("dir", d), ("entries", es)] => do pure (.tree (← strOf d) (← entriesOf es))
  | .obj [("history", q), ("changes", cs)] => do
    pure (.history (← strOf q) (← arrOf changeOf cs))
  | .obj [("change", i), ("info", info), ("edits", es)] => do
    pure (.change (← natOf i) (← optOf changeOf info) (← arrOf editOf es))
  | .obj [("search", n), ("paths", ps), ("lines", ls)] => do
    pure (.search (← strOf n) (← arrOf fileRefOf ps) (← arrOf hitOf ls))
  | .obj [("histories", hs)] => (arrOf histOf hs).map .histories
  | .obj [("path", q), ("raw", b)] => do pure (.raw (← strOf q) (← optOf natsOf b))
  | .obj [("raws", fs)] => (arrOf rawFileOf fs).map .raws
  | .obj [("changes", cs), ("files", fs), ("conflicts", cf), ("blames", bs), ("dirs", ds)] => do
    pure (.bundle (← arrOf changeOf cs) (← optOf (arrOf fileOf) fs) (← arrOf conflictOf cf)
      (← arrOf blameOf bs) (← arrOf dirOf ds))
  | _ => none

/-! ## Encode and decode -/

def encode (a : Answer) : String := String.ofList (toJ a).enc

/-- `encode`, written straight into a string (`Json.encS_eq`); the compiler
runs it in `encode`'s place. -/
def encodeS (a : Answer) : String := Json.encS (toJ a) ""

@[csimp] theorem encode_eq_encodeS : @encode = @encodeS := by
  funext a; simp [encode, encodeS, Json.encS_eq]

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


/-- `optOf` on a non-null value: both are constructor applications, so the
match reduces. -/
theorem optOf_strsJ (p : List String) : optOf strsOf (strsJ p) = some (some p) := by
  show (strsOf (strsJ p)).map some = some (some p)
  rw [strsOf_strsJ]; rfl

theorem optOf_changeJ (c : ChangeInfo) : optOf changeOf (changeJ c) = some (some c) := by
  show (changeOf (changeJ c)).map some = some (some c)
  rw [changeOf_changeJ]; rfl

theorem entryOut_entryJ (e : Entry) : entryOut (entryJ e) = some e := by
  cases e with
  | mk n d i c =>
    cases i with
    | none => simp [entryOut, entryJ, strOf, boolOf, optOf, optJ]
    | some f => simp [entryOut, entryJ, strOf, boolOf, optOf, optJ, natOf]

theorem entriesOf_entriesJ (es : Option (List Entry)) : entriesOf (entriesJ es) = some es := by
  cases es with
  | none => rfl
  | some es =>
    simp only [entriesJ, optJ, entriesOf, optOf, Option.map_eq_some_iff]
    exact ⟨es, arrOf_map es (fun e _ => entryOut_entryJ e), rfl⟩

theorem dirOf_dirJ (d : String × Option (List Entry)) : dirOf (dirJ d) = some d := by
  simp [dirOf, dirJ, strOf, entriesOf_entriesJ]

theorem opOf_opJ (o : OpOut) : opOf (opJ o) = some o := by
  cases o; simp [opOf, opJ, strOf]

theorem editOf_editJ (e : EditOut) : editOf (editJ e) = some e := by
  cases e with
  | mk k p t i d o =>
    have hi := arrOf_map i (fun l _ => lineOf_lineJ l)
    have hd := arrOf_map d (fun l _ => lineOf_lineJ l)
    have ho := arrOf_map o (fun x _ => opOf_opJ x)
    cases p with
    | none => simp [editOf, editJ, boolOf, optOf, optJ, strsOf_strsJ, hi, hd, ho]
    | some p => simp [editOf, editJ, boolOf, optJ, optOf_strsJ, strsOf_strsJ, hi, hd, ho]

theorem fileRefOf_fileRefJ (x : Nat × List String) : fileRefOf (fileRefJ x) = some x := by
  simp [fileRefOf, fileRefJ, natOf, strsOf_strsJ]

theorem hitOf_hitJ (h : HitOut) : hitOf (hitJ h) = some h := by
  simp [hitOf, hitJ, natOf, strOf, strsOf_strsJ]

theorem natsOf_natsJ (b : List Nat) : natsOf (natsJ b) = some b :=
  arrOf_map (f := natOf) (g := J.num) b (fun _ _ => rfl)

theorem optOf_natsJ (b : List Nat) : optOf natsOf (natsJ b) = some (some b) := by
  show (natsOf (natsJ b)).map some = some (some b)
  rw [natsOf_natsJ]; rfl

theorem rawFileOf_rawJ (x : List String × Option (List Nat)) : rawFileOf (rawJ x) = some x := by
  obtain ⟨p, b⟩ := x
  cases b with
  | none => simp [rawFileOf, rawJ, optOf, optJ, strsOf_strsJ]
  | some b => simp [rawFileOf, rawJ, optJ, optOf_natsJ, strsOf_strsJ]

theorem histOf_histJ (h : List String × List Nat) : histOf (histJ h) = some h := by
  simp [histOf, histJ, strsOf_strsJ, arrOf_map (f := natOf) (g := J.num) h.2 (fun _ _ => rfl)]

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
  | tree d es => simp [toJ, ofJ, strOf, entriesOf_entriesJ]
  | history q cs => simp [toJ, ofJ, strOf, arrOf_map cs (fun c _ => changeOf_changeJ c)]
  | change i info es =>
    have he := arrOf_map es (fun e _ => editOf_editJ e)
    cases info with
    | none => simp [toJ, ofJ, natOf, optOf, optJ, he]
    | some c => simp [toJ, ofJ, natOf, optJ, optOf_changeJ, he]
  | search n ps ls =>
    simp [toJ, ofJ, strOf, arrOf_map ps (fun x _ => fileRefOf_fileRefJ x),
      arrOf_map ls (fun h _ => hitOf_hitJ h)]
  | histories hs => simp [toJ, ofJ, arrOf_map hs (fun h _ => histOf_histJ h)]
  | raw q b =>
    cases b with
    | none => simp [toJ, ofJ, optOf, optJ, strOf]
    | some b => simp [toJ, ofJ, optJ, optOf_natsJ, strOf]
  | raws fs => simp [toJ, ofJ, arrOf_map fs (fun x _ => rawFileOf_rawJ x)]
  | bundle cs fs cf bs ds =>
    have h1 := arrOf_map cs (fun c _ => changeOf_changeJ c)
    have h3 := arrOf_map cf (fun x _ => conflictOf_conflictJ x)
    have h4 := arrOf_map bs (fun b _ => blameOf_blameJ b)
    have h5 := arrOf_map ds (fun d _ => dirOf_dirJ d)
    cases fs with
    | none => simp [toJ, ofJ, optOf, optJ, h1, h3, h4, h5]
    | some fs =>
      simp [toJ, ofJ, optOf, optJ, h1, h3, h4, h5, arrOf_map fs (fun f _ => fileOf_fileJ f)]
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
   .tree "" none, .tree "a/b" (some []),
   .tree "a" (some [⟨"b", true, none, true⟩, ⟨"c.txt", false, some 3, true⟩, ⟨"d", false, some 4, false⟩]),
   .history "" [], .history "a/b.txt" [⟨2, [1], [["f", "2"]], "bob", "fix", true⟩],
   .change 0 none [], .change 7 (some ⟨7, [], [], "", "", false⟩) [],
   .change 7 (some ⟨7, [1], [[], ["f", "1"]], "a", "i", true⟩)
     [⟨[], none, true, [], [], [⟨"mode: +x x/y.txt", "mode", "x/y.txt"⟩]⟩, ⟨["f", "1"], some ["x", "y.txt"], false, [⟨9, "line"⟩], [⟨3, "gone\n"⟩], []⟩],
   .search "" [] [], .search "x" [(1, ["a", "x.txt"])] [],
   .search "let" [(1, ["a"]), (2, [])] [⟨1, ["a"], 5, "  let x := 1", 3⟩, ⟨2, [], 6, "", 0⟩],
   .histories [], .histories [(["a"], [1, 2]), ([], [])],
   .raw "a" none, .raw "a/b.png" (some []), .raw "x" (some [0, 10, 137, 255]),
   .raws [], .raws [(["a"], none), (["b", "c.svg"], some [60, 115, 118, 103])],
   .bundle [] none [] [] [], .bundle [⟨1, [], [], "a", "", true⟩] (some [⟨1, ["a"], true⟩]) [(2, some ["b"])]
     [("a", 1, none), ("b", 2, some [⟨1, "a", "", [⟨3, "x"⟩]⟩])]
     [("", some [⟨"a", false, some 1, true⟩]), ("a", none)]]
#guard sampleAnswers.all fun a => decode (encode a) == some a
end Mochi.Forge.Wire
