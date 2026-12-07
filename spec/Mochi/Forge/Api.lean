import Mochi.Forge.Wire
import Mochi.Impl.Fast.CliRefine
import Mochi.Crash.Cli

/-!
# Forge API: typed queries, served by `mochi forge` (C8)

`Query` is what a client (an agent, the HTML viewer, a script) may ask;
`answer` computes a typed `Answer` (`Forge/Wire.lean`) from a `Src` with the
proved queries of `Forge/Repo.lean`. `serve` is the whole of what
`mochi forge QUERY` decides: it loads `.mochi` with the fast loader the
`mochi` binary uses (`FState.load`), reads the fast store as a `Src`
(`Src.ofF`), and prints `encode (answer src q)`, one JSON object.

* `forge_readonly`: routed through the store protocol (`runProc` in
  `spec/Main.lean`), the command has no batch: `mochi forge` never writes.
  `serve_quiet`: no action it returns touches a file.
* `serve_twin`: on every repository the fast `mochi` produces (the fast side
  of a `Twin`, under which `twin_outputs` proves the binary prints what the
  proved `mochi` prints), the load succeeds and the fast store reads
  faithfully (`faithful_ofF`) as the reference store of a repository built by
  the proved `mochi`, which is `Good`. So every theorem in `Forge/Repo.lean`
  applies to the answer.
* `serve_decode`: and a client that decodes the printed JSON
  (`Wire.decode`) gets exactly that answer back (`Wire.decode_encode`).
* `answer_*` restate each answer; `hunkOut_lines` says a hunk on the wire is
  the proved hunk with its line texts attached; `resolve_sound` says a path
  resolves to a live file with that path.

Line texts are display data: `lineText` decodes the stored bytes as UTF-8
(lossy only for invalid bytes) and carries no claim. `parseQuery` is the
command syntax, its own specification. Clients never compute anything the
forge has a query for: the viewer only renders `Answer`s.
-/

namespace Mochi.Forge.Api

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Repo Mochi.Forge.Wire

inductive Query where
  | changes
  | files
  | conflicts
  /-- Per-hunk provenance of the file at this path on `main`. -/
  | blame (path : String)
  /-- Changes, files, conflicts and the blame of every live file, in one load. -/
  | bundle
  deriving Repr, DecidableEq

def pathStr (p : List String) : String := "/".intercalate p

def pathOf (src : Src) (f : Nat) : Option (List String) :=
  ((files src).bind fun fs => fs.lookup f)

def resolve (src : Src) (q : String) : Option Nat :=
  ((files src).bind fun fs => fs.find? (pathStr ·.2 == q)).map (·.1)

/-- A line's text, as UTF-8 (lossy only for invalid bytes). -/
def lineText (text : Nat → Option Bytes) (x : Nat) : String :=
  match text x with
  | none => ""
  | some b => match String.fromUTF8? b.toByteArray with
    | some s => s
    | none => String.ofList (b.map fun u => Char.ofNat u.toNat)

/-- A proved hunk with its lines' texts attached. -/
def hunkOut (text : Nat → Option Bytes) (h : Hunk) : HunkOut :=
  ⟨h.change, h.agent, h.intent, h.lines.map fun x => ⟨x, lineText text x⟩⟩

/-- The files answer, the conflicts answer, and every live file's blame. -/
def filesOut (src : Src) : Option (List FileInfo) :=
  (files src).map fun fs => fs.map fun (f, p) => ⟨f, p, (src.doc f).isSome⟩

def conflictsOut (src : Src) : List (Nat × Option (List String)) := (conflicts src).map fun f => (f, pathOf src f)

def blamesOut (src : Src) : List (String × Nat × Option (List HunkOut)) :=
  ((files src).getD []).map fun (f, p) => (pathStr p, f, (blame src f).map (·.map (hunkOut src.text)))

def answer (src : Src) : Query → Answer
  | .changes => .changes (changes src)
  | .files => .files ((files src).map fun fs =>
      fs.map fun (f, p) => ⟨f, p, (src.doc f).isSome⟩)
  | .conflicts => .conflicts ((conflicts src).map fun f => (f, pathOf src f))
  | .blame q => match resolve src q with
    | none => .noFile q
    | some f => .blame q f ((blame src f).map (·.map (hunkOut src.text)))
  | .bundle => .bundle (changes src) (filesOut src) (conflictsOut src) (blamesOut src)

/-- What the fast store `mochi` writes holds, as a `Src`: the expanded
changes (the reference store, `SRel.store`), `main`, each file's lines by the
fast flatten (`flatten_eq`), the head tree's ops, and the texts. -/
def Src.ofF (st : FState) : Src :=
  ⟨st.storeOrder.toList.filterMap (fun c => st.changes[c]?.map st.expandChange), st.main.toList,
    fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines,
    (st.head.get treePath).treeOps.toList, fun x => st.texts[x]?⟩

/-! ## Serving -/

/-- `mochi forge changes | files | conflicts | blame PATH` (the arguments after `forge`). -/
def parseQuery : List String → Option Query
  | ["changes"] => some .changes
  | ["files"] => some .files
  | ["conflicts"] => some .conflicts
  | ["blame", p] => some (.blame p)
  | ["bundle"] => some .bundle
  | _ => none

def usage : String := "usage: mochi forge changes | files | conflicts | blame PATH | bundle\n"

/-- Everything `mochi forge` decides: load `.mochi` with the fast loader
`mochi` uses and print one JSON answer. -/
def serve (q : Query) (objBytes logBytes : Bytes) : List Action :=
  match FState.load objBytes logBytes with
  | .error e => [.err (e ++ "\n")]
  | .ok st => [say (encode (answer (Src.ofF st) q) ++ "\n")]

/-! ## Specifications -/

theorem answer_changes (src : Src) : answer src .changes = .changes (changes src) := rfl

theorem answer_conflicts (src : Src) :
    answer src .conflicts = .conflicts ((conflicts src).map fun f => (f, pathOf src f)) := rfl

theorem answer_blame (src : Src) (q : String) :
    answer src (.blame q) = match resolve src q with
      | none => .noFile q
      | some f => .blame q f ((blame src f).map (·.map (hunkOut src.text))) := rfl

theorem answer_files (src : Src) :
    answer src .files = .files ((files src).map fun fs =>
      fs.map fun (f, p) => ⟨f, p, (src.doc f).isSome⟩) := rfl

/-- A resolved path names a live file of the head tree. -/
theorem resolve_sound {src : Src} {q : String} {f : Nat} (hr : resolve src q = some f) :
    ∃ fs p, files src = some fs ∧ (f, p) ∈ fs ∧ pathStr p = q := by
  unfold resolve at hr
  cases hf : files src with
  | none => rw [hf] at hr; cases hr
  | some fs =>
    rw [hf] at hr
    simp only [Option.bind_some, Option.map_eq_some_iff] at hr
    obtain ⟨⟨f', p⟩, hfind, rfl⟩ := hr
    exact ⟨fs, p, rfl, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
/-- The fast store reads as the reference store it simulates. -/
theorem faithful_ofF {st : FState} (I : st.Inv) {s : EStore} (hr : st.SRel s) :
    Faithful (Src.ofF st) s := by
  refine ⟨hr.store.symm, hr.main.symm, fun f => ?_, ?_⟩
  · obtain ⟨⟨hcan, _⟩, hreg⟩ := I.head_fok (fileKey f)
    have hex := I.exOK hreg
    show FL.flatten st.env (st.head.get (fileKey f)).asLines = LinesS.flatten (s.head.get (fileKey f)).asLines
    rw [flatten_eq hcan hex, hr.head]
    rfl
  · show (st.head.get treePath).treeOps.toList = (s.head.get treePath).asTree.ops
    rw [hr.head]
    rfl
/-- **What `forge` prints is proved.** On every repository the fast `mochi`
produces (the fast side of a `Twin`), `forge` loads the store, which reads
faithfully as the reference store of a repository built by the proved
`mochi`, and prints the rendering of the answer computed from it. So every
theorem of `Forge/Repo.lean` applies to what is printed. -/
theorem serve_twin {fd rd : Disk} (h : Twin fd rd) (q : Query) :
    ∃ st cs, FState.load fd.objs fd.log = .ok st ∧ Cli.load rd.objs rd.log = .ok cs ∧ Built cs ∧
      BuiltInv.Good cs.store ∧ Faithful (Src.ofF st) cs.store ∧
      serve q fd.objs fd.log = [say (encode (answer (Src.ofF st) q) ++ "\n")] := by
  have hinv : TwinInv fd rd := by
    induction h with
    | init fd rd => exact twinInv_init fd rd
    | cmd c files _ hf hr ih => exact (twinStep ih c files hf hr).2
  obtain ⟨st, cs, hl, hlr, hb, I, hsr, -⟩ := hinv
  refine ⟨st, cs, hl, hlr, hb, built_good hb, faithful_ofF I hsr, ?_⟩
  unfold serve
  rw [hl]

/-- A hunk on the wire is the proved hunk: same change, provenance and line
ids, in order. -/
theorem hunkOut_lines (text : Nat → Option Bytes) (h : Hunk) :
    (hunkOut text h).change = h.change ∧ (hunkOut text h).agent = h.agent ∧
      (hunkOut text h).intent = h.intent ∧ (hunkOut text h).lines.map (·.id) = h.lines := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [hunkOut, List.map_map]
  exact List.map_id' _
/-- `serve` only prints: no action touches the store. -/
theorem serve_quiet (q : Query) (o l : Bytes) : ∀ a ∈ serve q o l, a.quiet = true := by
  unfold serve
  split <;> simp [Action.quiet, say]
/-- **`mochi forge` is read-only.** Routed through the store protocol, its
batch is empty, so `runProc` never begins a write, and its messages are
exactly what `serve` prints. -/
theorem forge_readonly (q : Query) (o l : Bytes) :
    Mochi.Crash.batchOf (serve q o l) = (none, serve q o l) := by
  unfold serve
  split <;> simp [Mochi.Crash.batchOf, say]
/-- What a client parses from `mochi forge` output is the proved answer. -/
theorem serve_decode {fd rd : Disk} (h : Twin fd rd) (q : Query) :
    ∃ st cs, FState.load fd.objs fd.log = .ok st ∧ Built cs ∧ BuiltInv.Good cs.store ∧
      Faithful (Src.ofF st) cs.store ∧
      serve q fd.objs fd.log = [say (encode (answer (Src.ofF st) q) ++ "\n")] ∧
      decode (encode (answer (Src.ofF st) q)) = some (answer (Src.ofF st) q) := by
  obtain ⟨st, cs, hl, -, hb, G, F, hs⟩ := serve_twin h q
  exact ⟨st, cs, hl, hb, G, F, hs, decode_encode _⟩
end Mochi.Forge.Api
