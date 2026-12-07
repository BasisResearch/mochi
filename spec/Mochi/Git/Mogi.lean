import Mochi.Git.HistoryFast

/-!
# `mogi import`: the pure core

Everything `mogi import` decides is here: parsing the command line, building
the verified store from what git printed, walking history, importing each
commit's tree into a Mochi tree and writing the report. The I/O shell
(`Mogi.lean`, listed in `docs/TCB.md`) only runs git and prints.

`--check` also exports each imported tree back to git objects and compares
them with git's; `put_get_commit` says this never fails, so it is a
demonstration, not a test the import relies on.
-/

namespace Mochi.Git.Mogi

structure Opts where
  dir : String
  rev : String := "HEAD"
  /-- `none`: every commit reachable from `rev`. -/
  limit : Option Nat := some 1
  check : Bool := false
  /-- Import into the Mochi repository in the current directory. -/
  mochi : Bool := false
  /-- Commits per window for `--mochi`. -/
  window : Nat := 256
  deriving Repr

inductive Cmd
  | help
  | import (o : Opts)
  deriving Repr

def usage : String :=
  "usage: mogi import [-n N | --history] [--check | --mochi [--window K]] <git-dir> [<rev>]\n\n" ++
  "Import the tree of <rev> (default HEAD) into a Mochi tree; with -n N the\n" ++
  "N most recent commits, with --history every commit reachable from <rev>.\n" ++
  "--check exports each Mochi tree back to git objects and compares hashes.\n" ++
  "--mochi records the commits, along first parents, oldest first, as changes\n" ++
  "in the Mochi repository in the current directory (created if absent),\n" ++
  "K commits at a time (default 256), so memory stays bounded.\n"

def parseImport (o : Opts) : List String → Except String Opts
  | "--check" :: r => parseImport { o with check := true } r
  | "--mochi" :: r => parseImport { o with mochi := true } r
  | "--window" :: k :: r =>
    match k.toNat? with
    | some (n + 1) => parseImport { o with window := n + 1 } r
    | _ => .error s!"--window expects a positive number, got {k}"
  | "--history" :: r => parseImport { o with limit := none } r
  | "-n" :: n :: r =>
    match n.toNat? with
    | some k => parseImport { o with limit := some k } r
    | none => .error s!"-n expects a number, got {n}"
  | [d] => .ok { o with dir := d }
  | [d, rev] => .ok { o with dir := d, rev := rev }
  | _ => .error usage

def parseArgs : List String → Except String Cmd
  | ["help"] | ["--help"] | ["-h"] | [] => .ok .help
  | "import" :: r => .import <$> parseImport { dir := "" } r
  | _ => .error usage

/-- The `git rev-list` arguments that select the objects to load. -/
def revListArgs (o : Opts) (head : String) : List String :=
  match o.limit with
  | some n => [s!"--max-count={n}", head]
  | none => [head]

/-- One commit's report line; the cache is shared with later commits. -/
def importOne (H : HashFn) (s : Store) (check : Bool) (cache : Cache) (c : Bytes) :
    (String × Bool) × Cache :=
  let tree := (s.commit H c).bind Headed.tree
  match tree with
  | none => ((s!"{hexString c} error: missing commit or tree line\n", false), cache)
  | some t =>
    match resolveMemo H s.fetch maxDepth t cache with
    | .error e => ((s!"{hexString c} error: {e}\n", false), cache)
    | .ok (es, cache) =>
      let snap := toSnap 0 es
      let line := s!"{hexString c} tree {hexString t}: {snap.ops.length} entries, {snap.data.length} files"
      if check then
        match exportTree H maxDepth snap with
        | some (root, objs) =>
          let same := root == t && objs.all fun p => s.fetch p.1 == some p.2
          ((line ++ (if same then s!", export ok ({objs.length} objects)\n" else ", EXPORT MISMATCH\n"), same),
            cache)
        | none => ((line ++ ", EXPORT FAILED\n", false), cache)
      else ((line ++ "\n", true), cache)

/-- The whole import, from what the shell gathered: the object format, the
commit `rev` names (both as `git rev-parse` printed them) and the
`cat-file --batch` output. Returns the report and whether every commit
imported. -/
def runImport (o : Opts) (format head : String) (batch : ByteArray) : String × Bool :=
  match HashFn.ofFormat format.trimAscii.toString, unhex (ascii head.trimAscii.toString) with
  | none, _ => (s!"unknown object format {format.trimAscii.toString}\n", false)
  | _, none => (s!"bad commit id {head.trimAscii.toString}\n", false)
  | some H, some h =>
    let s := ofBatch H batch
    let n := o.limit.getD s.size
    let commits := history H s (4 * s.size + 4) n [h] {} []
    let (lines, _) := commits.foldl (fun (acc, cache) c =>
      let (l, cache) := importOne H s o.check cache c
      (acc ++ [l], cache)) (([] : List (String × Bool)), ({} : Cache))
    let ok := lines.all (·.2)
    let bad := (lines.filter (!·.2)).length
    (String.join (lines.map (·.1)) ++
      s!"{commits.length} commits, {s.size} objects, {bad} failed\n", ok)

/-! ## `mogi import --mochi`, window by window

The shell asks git for the first-parent commits (`rev-list --first-parent
--reverse`), then for each window of them fetches their objects and calls
`importWindow`, performing the actions it returns. Everything else is here
and proved (`importWindow_twin`); the commit list from git is not trusted,
since `importWindow` checks that each window continues the first-parent
chain. -/

/-- `l` cut into pieces of `k` (the last may be shorter). -/
def chunks {α : Type} (k : Nat) (l : List α) : List (List α) :=
  if k = 0 then [l] else go l.length l
where
  go : Nat → List α → List (List α)
    | 0, _ => []
    | _, [] => []
    | n + 1, l => l.take k :: go n (l.drop k)

/-- Start: the hash function and the Mochi store loaded from its files. -/
def startMochi (format : String) (objBytes logBytes : Bytes) : Except String Session := do
  let some H := HashFn.ofFormat format.trimAscii.toString
    | throw s!"unknown object format {format.trimAscii.toString}"
  match Mochi.Impl.Fast.FState.load objBytes logBytes with
  | .error e => throw s!"cannot load the Mochi repository: {e}"
  | .ok st => pure ⟨H, st, none, 0⟩

/-- The windows to import, from `git rev-list --first-parent --reverse`
output (oldest first): the last `o.limit` commits, `o.window` at a time. -/
def planWindows (o : Opts) (revs : String) : Except String (List (List Bytes)) := do
  let lines := (revs.splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ "")
  let commits ← lines.mapM fun l => match unhex (ascii l) with
    | some h => pure h
    | none => throw s!"bad commit id {l}"
  let commits := match o.limit with
    | some n => commits.drop (commits.length - n)
    | none => commits
  pure (chunks o.window commits)

def windowArgs (w : List Bytes) : List String := w.map hexString

def finishMessage (s : Session) : String := s!"{s.done} commits imported as changes\n"

end Mochi.Git.Mogi
