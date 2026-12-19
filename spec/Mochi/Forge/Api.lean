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
* `answer_*` restate each answer; `hunkOut_lines`, `editOut_ids` and
  `hitOut_eq` say that a hunk, an edit and a search hit on the wire are the
  proved ones with their line texts attached; `resolve_sound` says a path
  resolves to a live file with that path.
* The C16 views (`Forge/Views.lean`): `tree DIR`, `history PATH`, `change N`
  and `search NEEDLE`, plus every directory's entries inside `bundle`. Their
  specifications are `Views.mem_entries`/`entry_file`/`entry_dir`/
  `entry_complete`, `Views.history_sound`, `Views.change_edits_sound` and
  `Views.searchLines_sound`/`searchLines_complete`.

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
  /-- Changes, files, conflicts, the blame of every live file and every
  directory's entries, in one load. -/
  | bundle
  /-- One directory's entries (`""` is the root). -/
  | tree (dir : String)
  /-- The landed changes that wrote a file at or under this path. -/
  | history (path : String)
  /-- One change: its row and what it edited. -/
  | change (id : Nat)
  /-- The live paths and the lines containing this needle. -/
  | search (needle : String)
  /-- Every directory's and every live file's history, in one load. -/
  | histories
  /-- A file's bytes, as the site publishes them. -/
  | raw (path : String)
  /-- Every live file's bytes, in one load. -/
  | raws
  deriving Repr, DecidableEq

open Mochi.Forge.Views (pathParts)

/-- A line's text, as UTF-8 (lossy only for invalid bytes); `Views.lineText`,
under the name clients already use. Display data: it carries no claim beyond
"these are the bytes the store holds for this line". -/
def lineText (text : Nat → Option Bytes) (x : Nat) : String := Views.lineText text x

def pathOf (src : Src) (f : Nat) : Option (List String) :=
  ((files src).bind fun fs => fs.lookup f)

def resolve (src : Src) (q : String) : Option Nat :=
  ((files src).bind fun fs => fs.find? (pathStr ·.2 == q)).map (·.1)

/-- A proved hunk with its lines' texts attached. -/
def hunkOut (text : Nat → Option Bytes) (h : Hunk) : HunkOut :=
  ⟨h.change, h.agent, h.intent, h.lines.map fun x => ⟨x, lineText text x⟩⟩

/-- The files answer, the conflicts answer, and every live file's blame. -/
def filesOut (src : Src) : Option (List FileInfo) :=
  (files src).map fun fs => fs.map fun (f, p) => ⟨f, p, (src.doc f).isSome⟩

def conflictsOut (src : Src) : List (Nat × Option (List String)) := (conflicts src).map fun f => (f, pathOf src f)

def blamesOut (src : Src) : List (String × Nat × Option (List HunkOut)) :=
  ((files src).getD []).map fun (f, p) => (pathStr p, f, (blame src f).map (·.map (hunkOut src.text)))

/-- Every directory of the tree with its entries (`Views.entries`). -/
def dirsOut (src : Src) : List (String × Option (List Views.Entry)) :=
  (Views.dirPaths ((files src).getD [])).map fun p => (pathStr p, Views.entries src p)

/-- The path of inode `f` on main, or its number when main no longer has it (a file the
change removed, or one a later change renamed away). -/
def opPath (src : Src) (f : Nat) : String :=
  match (((files src).getD []).find? fun x => x.1 == f) with
  | some (_, p) => pathStr p
  | none => s!"(inode {f})"

/-- **A tree op in words** (C31-R-empty-duplicate-landing): what a reader needs to tell a
mode change from an empty one. A symlink names its target, read from the file's own bytes
the way a checkout writes them, so `mochi show` of a landed symlink reads `symlink: a -> b`.
-/
def opOut (src : Src) (o : Tree.Op) : OpOut :=
  match o.raw with
  | .chmod f _ _ k =>
    let p := opPath src f
    match k with
    | .exe => ⟨s!"mode: +x {p}", "mode", p⟩
    | .file => ⟨s!"mode: -x {p}", "mode", p⟩
    | .dir => ⟨s!"mode: directory {p}", "mode", p⟩
    | .link =>
      match (Views.rawOf src f).map (fun b => String.ofList (b.map (fun c => Char.ofNat c.toNat))) with
      | some t => ⟨s!"symlink: {p} -> {t}", "mode", p⟩
      | none => ⟨s!"symlink: {p}", "mode", p⟩
  | .mk _ n _ => ⟨s!"add: {n}", "add", n⟩
  | .mv f _ n => let p := opPath src f; ⟨s!"rename: {p} -> {n}", "rename", p⟩
  | .rm f => let p := opPath src f; ⟨s!"remove: {p}", "remove", p⟩

/-- A proved edit with the texts of the lines it inserted and deleted. -/
def editOut (src : Src) (e : Views.Edit) : EditOut :=
  ⟨e.key, e.path, e.tree, e.ins.map fun x => ⟨x, lineText src.text x⟩,
    e.del.map fun x => ⟨x, lineText src.text x⟩, []⟩

/-- **The tree ops a change made, attached to its tree edit** (C31-R-empty-duplicate-landing).
`editOut` is unchanged -- it is about one edit's lines -- so the ops are put on here, where
the change itself is in hand. `Remote.FlatReads.changeFl` does the same from the same change,
so the daemon's flat answer and this one still agree. -/
def withOps (src : Src) (c : Change R) (e : EditOut) : EditOut :=
  if e.tree then { e with ops := (c.opsAt []).map (opOut src) } else e

def editsOut (src : Src) (c : Change R) : List EditOut :=
  (Views.editsOf src c).map (fun e => withOps src c (editOut src e))

/-- Bytes on the wire: one number per byte (`bytes_roundtrip`). -/
def bytesOut (b : Bytes) : List Nat := b.map (·.toNat)

/-- A proved hit with its line's text. -/
def hitOut (src : Src) (h : Views.Hit) : HitOut :=
  ⟨h.inode, h.path, h.line, lineText src.text h.line, h.change⟩

def answer (src : Src) : Query → Answer
  | .changes => .changes (changes src)
  | .files => .files ((files src).map fun fs =>
      fs.map fun (f, p) => ⟨f, p, (src.doc f).isSome⟩)
  | .conflicts => .conflicts ((conflicts src).map fun f => (f, pathOf src f))
  | .blame q => match resolve src q with
    | none => .noFile q
    | some f => .blame q f ((blame src f).map (·.map (hunkOut src.text)))
  | .bundle => .bundle (changes src) (filesOut src) (conflictsOut src) (blamesOut src) (dirsOut src)
  | .tree d => .tree d (Views.entries src (pathParts d))
  | .history q => .history q (Views.history src (pathParts q))
  | .change i => match Views.changeAt src i with
    | none => .change i none []
    | some c => .change i (some (ChangeInfo.of src.main c)) (editsOut src c)
  | .search n => .search n (Views.searchPaths src n)
      ((Views.searchLines src (owner src) n).map (hitOut src))
  | .histories => .histories (Views.histories src)
  | .raw q => match resolve src q with
    | none => .noFile q
    | some f => .raw q ((Views.rawOf src f).map bytesOut)
  | .raws => .raws ((Views.raws src).map fun x => (x.1, x.2.map bytesOut))

/-- What the fast store `mochi` writes holds, as a `Src`: the expanded
changes (the reference store, `SRel.store`), `main`, each file's lines by the
fast flatten (`flatten_eq`), the head tree's ops, and the texts. -/
def Src.ofF (st : FState) : Src :=
  ⟨st.storeOrder.toList.filterMap (fun c => st.changes[c]?.map st.expandChange), st.main.toList,
    fun f => FL.flatten st.env (st.head.get (fileKey f)).asLines,
    (st.head.get treePath).treeOps.toList, fun x => st.texts[x]?.map (·.toList)⟩

/-! ## Serving -/

/-- The command syntax (its own specification, like `Cli.parse`). -/
def parseQuery : List String → Option Query
  | ["changes"] => some .changes
  | ["files"] => some .files
  | ["conflicts"] => some .conflicts
  | ["blame", p] => some (.blame p)
  | ["bundle"] => some .bundle
  | ["tree"] => some (.tree "")
  | ["tree", d] => some (.tree d)
  | ["history", p] => some (.history p)
  | ["change", i] => i.toNat?.map Query.change
  | ["search", n] => some (.search n)
  | ["histories"] => some .histories
  | ["raw", p] => some (.raw p)
  | ["raws"] => some .raws
  | _ => none

def usage : String :=
  "usage: mochi forge changes | files | conflicts | blame PATH | bundle | tree [DIR] | " ++
    "history PATH | histories | change N | search NEEDLE | raw PATH | raws\n"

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

theorem answer_tree (src : Src) (d : String) :
    answer src (.tree d) = .tree d (Views.entries src (pathParts d)) := rfl

theorem answer_history (src : Src) (q : String) :
    answer src (.history q) = .history q (Views.history src (pathParts q)) := rfl

theorem answer_change (src : Src) (i : Nat) :
    answer src (.change i) = match Views.changeAt src i with
      | none => .change i none []
      | some c => .change i (some (ChangeInfo.of src.main c)) (editsOut src c) := rfl

theorem answer_histories (src : Src) :
    answer src .histories = .histories (Views.histories src) := rfl

theorem answer_raw (src : Src) (q : String) :
    answer src (.raw q) = match resolve src q with
      | none => .noFile q
      | some f => .raw q ((Views.rawOf src f).map bytesOut) := rfl

theorem answer_raws (src : Src) :
    answer src .raws = .raws ((Views.raws src).map fun x => (x.1, x.2.map bytesOut)) := rfl

/-- **The numbers on the wire are the bytes.** A client that reads them back
as bytes has exactly the file (`Views.raw_denotes`, `checkout_raw`). -/
theorem bytes_roundtrip (b : Bytes) : (bytesOut b).map (fun n => UInt8.ofNat n) = b := by
  simp only [bytesOut, List.map_map]
  have : ((fun n => UInt8.ofNat n) ∘ fun x : UInt8 => x.toNat) = id := by
    funext x; simp
  rw [this, List.map_id]

theorem answer_search (src : Src) (n : String) :
    answer src (.search n) = .search n (Views.searchPaths src n)
      ((Views.searchLines src (owner src) n).map (hitOut src)) := rfl

/-- An edit on the wire is the proved edit with its lines' texts attached. -/
theorem editOut_ids (src : Src) (e : Views.Edit) :
    (editOut src e).key = e.key ∧ (editOut src e).path = e.path ∧ (editOut src e).tree = e.tree ∧
      (editOut src e).ins.map (·.id) = e.ins ∧ (editOut src e).del.map (·.id) = e.del := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp only [editOut, List.map_map] <;> exact List.map_id' _

/-- A hit on the wire is the proved hit with its line's text attached. -/
theorem hitOut_eq (src : Src) (h : Views.Hit) :
    (hitOut src h).inode = h.inode ∧ (hitOut src h).path = h.path ∧
      (hitOut src h).line = h.line ∧ (hitOut src h).change = h.change :=
  ⟨rfl, rfl, rfl, rfl⟩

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
