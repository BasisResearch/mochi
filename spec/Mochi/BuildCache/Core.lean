import Std.Data.HashSet
import Mochi.Git.Hash.Sha256.Api
import Mochi.Git.Hash.Sha256.Hex

/-!
# Shared Lake build cache: the core (C15a)

Lake build outputs (`.olean`, `.ilean`, `.trace`, `.c`, objects) are derived data. The
cache stores them as *entries*: what one build step read (`ins`: workspace paths with
the SHA-256 of their bytes, and pseudo-inputs such as `@platform`), the entries it built
on (`deps`, by key), and what it wrote (`outs`: paths under `.lake/build` with the
SHA-256 of their bytes; the bytes are blobs addressed by that hash).

An index is a list of `(key, entry)` records, read in order; a key means its *first*
record (`find`). `mochi build-cache get` uses an entry only when it is `Valid`: its own
recorded inputs and, recursively, those of every entry it builds on equal the
workspace's (`valid_recorded`). `get_sound` says every file the plan writes comes from
such an entry. That the outputs are then the ones Lake would build is Lake's business
(its trace hashing, `docs/TCB.md`).

Nothing here trusts the index: a malformed, hostile or cyclic index can only make the
plan smaller.
-/

namespace Mochi.BuildCache

open Std

/-- One build step: what it read, the steps it built on, what it wrote. -/
structure Entry where
  ins  : List (String × String)
  deps : List String
  outs : List (String × String)
deriving DecidableEq, Repr, Inhabited

abbrev Index := List (String × Entry)

/-- The workspace: a path's recorded value (the SHA-256 of its bytes, or a pseudo-input's
value), if it has one. -/
abbrev WS := String → Option String

/-- A key means its first record. -/
def find (idx : Index) (k : String) : Option Entry := (idx.find? (·.1 == k)).map (·.2)

def keys (idx : Index) : List String := idx.map (·.1)

/-! ## The statement -/

/-- `k` may be used in workspace `ws`: its entry's inputs are the workspace's, and so are
those of every entry it builds on. -/
inductive Valid (idx : Index) (ws : WS) : String → Prop
  | mk {k : String} {e : Entry} : find idx k = some e →
      (∀ p h, (p, h) ∈ e.ins → ws p = some h) →
      (∀ d ∈ e.deps, Valid idx ws d) → Valid idx ws k

/-- The inputs recorded for `k`: its entry's, and those of every entry it builds on. -/
inductive Recorded (idx : Index) : String → String × String → Prop
  | own {k : String} {e : Entry} {ph} : find idx k = some e → ph ∈ e.ins → Recorded idx k ph
  | dep {k : String} {e : Entry} {d ph} : find idx k = some e → d ∈ e.deps →
      Recorded idx d ph → Recorded idx k ph

/-- **The cache-use condition.** A valid entry's recorded inputs, all the way down, are
exactly the workspace's: each recorded path has the recorded hash in the workspace. -/
theorem valid_recorded {idx : Index} {ws : WS} {k : String} {ph : String × String}
    (hv : Valid idx ws k) (hr : Recorded idx k ph) : ws ph.1 = some ph.2 := by
  induction hr with
  | own hf hm =>
    cases hv with
    | mk hf' hins _ => rw [hf] at hf'; cases hf'; exact hins _ _ hm
  | dep hf hd _ ih =>
    cases hv with
    | mk hf' _ hdeps => rw [hf] at hf'; cases hf'; exact ih (hdeps _ hd)

/-! ## The plan: one pass over the index -/

def insOk (ws : WS) (e : Entry) : Bool := e.ins.all fun ph => ws ph.1 == some ph.2

/-- Claim each path of `ps` once: `none` if one is already claimed (or repeats). -/
def claim (c : HashSet String) : List String → Option (HashSet String)
  | [] => some c
  | p :: ps => if c.contains p then none else claim (c.insert p) ps

/-- One pass: `seen` are the keys of the records already read, `good` the valid keys
among them, `claimed` the paths already planned. A record is considered only at its
key's first occurrence; it is good if its inputs are the workspace's and its deps are
good; a good record is planned unless one of its paths is already planned. -/
def scan (ws : WS) : Index → HashSet String → HashSet String → HashSet String →
    List (String × String) → HashSet String × List (String × String)
  | [], _, good, _, plan => (good, plan)
  | (k, e) :: rest, seen, good, claimed, plan =>
    if seen.contains k then scan ws rest seen good claimed plan
    else if insOk ws e && e.deps.all good.contains then
      match claim claimed (e.outs.map (·.1)) with
      | some c => scan ws rest (seen.insert k) (good.insert k) c (plan ++ e.outs)
      | none => scan ws rest (seen.insert k) (good.insert k) claimed plan
    else scan ws rest (seen.insert k) good claimed plan

/-- The valid keys and the files to write (path under `.lake/build`, blob hash). -/
def plan (ws : WS) (idx : Index) : HashSet String × List (String × String) :=
  scan ws idx ∅ ∅ ∅ []

/-! ## Keys -/

/-- The bytes a key hashes: one line per input and per dep. -/
def keyText (ins : List (String × String)) (deps : List String) : String :=
  String.join (ins.map fun (p, h) => s!"i {p} {h}\n") ++ String.join (deps.map fun d => s!"d {d}\n")

def sha256Hex (b : ByteArray) : String := Hash.Sha256.Hex.encode (Hash.Sha256.sha256 b).bytes

def keyOf (ins : List (String × String)) (deps : List String) : String :=
  sha256Hex (keyText ins deps).toUTF8

/-- Every record's key is the hash of its inputs and deps (`get` drops the others). -/
def WellKeyed (idx : Index) : Prop := ∀ r ∈ idx, r.1 = keyOf r.2.ins r.2.deps

def keyed (idx : Index) : Index := idx.filter fun r => r.1 == keyOf r.2.ins r.2.deps

/-! ## The index file: one record per line

`R KEY NI P H .. ND D .. NO P H ..`, single spaces. Paths and hashes have no
whitespace (`put` refuses such paths). A line that does not decode is skipped. -/

def encodeEntry (k : String) (e : Entry) : String :=
  let toks := ["R", k, toString e.ins.length] ++ e.ins.flatMap (fun (p, h) => [p, h]) ++
    [toString e.deps.length] ++ e.deps ++
    [toString e.outs.length] ++ e.outs.flatMap (fun (p, h) => [p, h])
  " ".intercalate toks ++ "\n"

def takePairs : Nat → List String → Option (List (String × String) × List String)
  | 0, ts => some ([], ts)
  | n + 1, a :: b :: ts => (takePairs n ts).map fun (ps, r) => ((a, b) :: ps, r)
  | _ + 1, _ => none

def decodeLine (l : String) : Option (String × Entry) :=
  match l.splitOn " " with
  | "R" :: k :: ni :: rest => do
    let (ins, rest) ← takePairs (← ni.toNat?) rest
    let nd :: rest := rest | none
    let nd ← nd.toNat?
    let deps := rest.take nd
    if deps.length ≠ nd then none
    let no :: rest := rest.drop nd | none
    let (outs, rest) ← takePairs (← no.toNat?) rest
    if rest ≠ [] then none
    some (k, ⟨ins, deps, outs⟩)
  | _ => none

def decodeIndex (s : String) : Index :=
  (s.splitOn "\n").filterMap decodeLine

/-! ## `get` -/

/-- The files `get` writes into `.lake/build`: (path, blob hash). -/
def getPlan (ws : WS) (indexText : String) : List (String × String) :=
  (plan ws (keyed (decodeIndex indexText))).2

/-- A fetched blob is written only if its bytes have the planned hash. -/
def blobOk (expected : String) (bytes : ByteArray) : Bool := sha256Hex bytes == expected

/-! ## `put` -/

/-- One build step of the workspace, before it has a key: deps are unit names. -/
structure Step where
  name : String
  ins  : List (String × String)
  deps : List String
  outs : List (String × String)
deriving Repr, Inhabited

/-- Key the units whose deps all have keys, in list order; `known` maps names to keys. -/
def putPass : List Step → List (String × String) → List Step → Index →
    List (String × String) × List Step × Index
  | [], known, wait, out => (known, wait.reverse, out)
  | u :: us, known, wait, out =>
    match u.deps.mapM (fun d => known.lookup d) with
    | some ks =>
      let k := keyOf u.ins ks
      putPass us ((u.name, k) :: known) wait (out ++ [(k, ⟨u.ins, ks, u.outs⟩)])
    | none => putPass us known (u :: wait) out

/-- Records for every unit whose deps can be keyed (a cycle or a missing dep leaves
units out), each after the records of its deps. -/
def putRecords : Nat → List Step → List (String × String) → Index → Index
  | 0, _, _, out => out
  | fuel + 1, us, known, out =>
    let (known', wait, out') := putPass us known [] out
    if wait.length < us.length then putRecords fuel wait known' out' else out'

/-- What `put` appends to an index: the new records whose keys it does not have. -/
def putAppend (old : Index) (us : List Step) : Index :=
  let ks : HashSet String := HashSet.ofList (keys old)
  (putRecords us.length us [] []).filter fun r => !ks.contains r.1

/-! ## Workspace facts the shell feeds in -/

/-- `Mochi/Impl/Store.lean` ↦ `Mochi.Impl.Store`. -/
def modOfPath (p : String) : Option String :=
  if p.endsWith ".lean" then some (".".intercalate ((p.dropEnd 5).toString.splitOn "/")) else none

/-- Every token after `import` (and the one after that, for `import all M`): a superset of
a Lean file's imports, as long as each import is written as `import M` with whitespace
around (`docs/TCB.md`). Over-approximating only costs cache hits. -/
def importsOf (src : String) : List String :=
  let toks := (src.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ "")
  go toks
where
  go : List String → List String
    | "import" :: a :: rest => a :: (rest.head?.toList ++ go (a :: rest))
    | _ :: rest => go rest
    | [] => []

/-- An output under `lib/lean/` or `ir/`: its module stem (`Mochi/Store`) and whether
it is a platform object (`.c.o…`). -/
def classify (p : String) : Option (String × Bool) :=
  let rel? := if p.startsWith "lib/lean/" then some (p.drop 9).toString
    else if p.startsWith "ir/" then some (p.drop 3).toString else none
  rel?.bind fun rel =>
    let parts := rel.splitOn "/"
    let base := parts.getLast!
    match base.splitOn "." with
    | stem :: ext :: exts =>
      let dir := parts.dropLast
      some ("/".intercalate (dir ++ [stem]), ext == "c" && exts.head? == some "o")
    | _ => none

/-- The units of a built workspace: for every module with outputs, a module unit
(sources and the env files; portable outputs) and, if it has objects, an object unit
(`@platform`; built on the module unit). `srcs` are (path, hash) of the `.lean` files,
`env` the toolchain, lakefile and manifest inputs, `imps` each module's imports. -/
def units (srcs env : List (String × String)) (platform : String)
    (imps : String → List String) (outs : List (String × String)) : List Step :=
  let mods := srcs.filterMap fun (p, h) => (modOfPath p).map fun m => (m, p, h)
  let names := mods.map (·.1)
  mods.flatMap fun (m, p, h) =>
    let stem := (p.dropEnd 5).toString
    let mine := outs.filter fun (q, _) => (classify q).map (·.1) == some stem
    let portable := mine.filter fun (q, _) => (classify q).map (·.2) == some false
    let objs := mine.filter fun (q, _) => (classify q).map (·.2) == some true
    if portable.isEmpty then [] else
    let deps := ((imps p).filter fun i => i ≠ m && names.contains i).eraseDups
    let mu : Step := ⟨m, (p, h) :: env, deps, portable⟩
    if objs.isEmpty then [mu] else [mu, ⟨m ++ ":o", [("@platform", platform)], [m], objs⟩]

end Mochi.BuildCache
