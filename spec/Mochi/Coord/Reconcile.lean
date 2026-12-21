import Mochi.Remote.WorkspaceDiff

/-!
Compare an immutable landing to its own parent and the current head. No
workspace, reply actions, or mutable store are involved. "Preserved" refers to
the file edit, never to program semantics. A second witness besides exact
bytes is a checked diff containing each original hunk at its original base
coordinate. Ambiguous repeats and reinserted deletions need review.
-/
namespace Mochi.Coord.Reconcile
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast
open Mochi.Foot Mochi.Forge.Json Mochi.Remote

inductive Status where
  | preserved | missing | uncertain
  deriving BEq, DecidableEq, Repr

def Status.label : Status → String
  | .preserved => "preserved"
  | .missing => "missing"
  | .uncertain => "uncertain"

structure Row where
  path : Path
  status : Status
  reason : String
  intended : String := ""
  delta : String := ""
  deriving BEq, Repr

def allPreserved (rows : List Row) : Bool :=
  !rows.isEmpty && rows.all (fun r => decide (r.status = .preserved))

theorem allPreserved_iff (rows : List Row) :
    allPreserved rows = true ↔ rows ≠ [] ∧ ∀ r ∈ rows, r.status = .preserved := by
  simp [allPreserved]

def json (rows : List Row) : J :=
  .arr (rows.map fun r => .obj [
    ("path", .str (pathStr r.path)), ("status", .str r.status.label),
    ("reason", .str r.reason), ("intended", .str r.intended), ("delta", .str r.delta)])

def render (rows : List Row) : String :=
  String.join (rows.map fun r =>
    s!"{r.status.label} {pathStr r.path} ({r.reason})\n" ++
    (if r.status == .preserved || r.intended.isEmpty then "" else
      "  base -> intended\n" ++ r.intended ++ "\n") ++
    (if r.delta.isEmpty then "" else "  head -> intended (review before applying)\n" ++ r.delta ++ "\n"))

abbrev Hunk := Nat × List Bytes × List Bytes

def edits (atLine : Nat) : List Report.Seg → List Hunk
  | [] => []
  | .keep _ :: rest => edits (atLine + 1) rest
  | .change old new :: rest => (atLine, old, new) :: edits (atLine + old.length) rest

def hunks (a b : List Bytes) : List Hunk := edits 1 (Report.diffSegs a b)

/-- An insert must carry fresh, unique text. A removal must still be absent.
A deleted block copied elsewhere, repeated line or adjacent edit is ambiguous. -/
def retained (base wanted head : List Bytes) : Bool :=
  let goal := hunks base wanted
  let actual := hunks base head
  !goal.isEmpty && goal.all fun h =>
    actual.contains h && h.2.1.all (fun l => !head.contains l) &&
      h.2.2.all (fun l => !base.contains l && head.count l == 1)

theorem retained_hunks {base wanted head : List Bytes} (h : retained base wanted head = true) :
    ∀ e ∈ hunks base wanted, e ∈ hunks base head ∧
      (∀ l ∈ e.2.1, l ∉ head) ∧ (∀ l ∈ e.2.2, l ∉ base ∧ head.count l = 1) := by
  simp only [retained, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  simp only [← Bool.not_eq_true, List.contains_iff_mem] at h
  intro e he
  exact ⟨(h.2 e he).1.1, (h.2 e he).1.2, (h.2 e he).2⟩

/-- Missing files and empty files must be distinct, as must file modes. -/
abbrev File := Option (Tree.Kind × Bytes)

def body (f : File) := f.map Prod.snd

def describe : File → String
  | none => "absent"
  | some (k,b) =>
    let kind := match k with
      | .file => "file" | .dir => "dir" | .exe => "exe" | .link => "link"
    s!"{kind} {b.length} bytes"

def smallText (a : Bytes) : Bool :=
  a.length ≤ 512000 && !WorkspaceDiff.binary a && a.count nl ≤ 4000

def delta (a b : File) : String :=
  let x := (body a).getD []
  let y := (body b).getD []
  describe a ++ " -> " ++ describe b ++
    (if x == y then "" else if smallText x && smallText y then
      "\n" ++ Report.hunks (splitLines x) (splitLines y)
    else "\nBinary or large file differs. Compare the numbered checkouts.")

def patch (a b c : File) : Bool :=
  match a, b, c with
  | some (_,x), some (k,y), some (l,z) =>
    decide (k = l) && decide (k ≠ .link) &&
      smallText x && smallText y && smallText z &&
      retained (splitLines x) (splitLines y) (splitLines z)
  | _, _, _ => false

def verdict (a b c : File) : Status × String :=
  if b = c then (.preserved, "exact path, bytes and mode")
  else if a = c then (.missing, "head matches base")
  else if c.isNone then (.missing, "file absent from head")
  else if patch a b c then (.preserved, "original hunks retained at the same base lines")
  else (.uncertain, "head differs from both base and intended version")

theorem preserved_iff (a b c : File) :
    (verdict a b c).1 = .preserved ↔ b = c ∨
      (a ≠ c ∧ c.isNone = false ∧ patch a b c = true) := by
  unfold verdict
  split
  · simp [*]
  split
  · simp [*]
  split
  · simp [*]
  split <;> simp [*]

def compareFile (p : Path) (a b c : File) : Row :=
  let (s,why) := verdict a b c
  ⟨p,s,why,if s == .preserved then "" else delta a b,
    if s == .preserved then "" else delta c b⟩

def unknown (p : Path) (why : String) : Row := {path := p, status := .uncertain, reason := why}

def plain (b : Option Bytes) : File := b.map fun x => (.file,x)

def run (base original resolved : WorkspaceB) (conflicts : List Path) : List Row :=
  let head := PathCache.firstMap resolved
  let duplicate := head.size != resolved.length ||
    (PathCache.firstMap original).size != original.length ||
    (PathCache.firstMap base).size != base.length
  (WorkspaceDiff.entriesA original base).map fun e =>
    if duplicate then unknown e.path "duplicate workspace path"
    else if conflicts.contains e.path then
      {unknown e.path "unresolved conflict" with intended := delta (plain e.before) (plain e.after)}
    else compareFile e.path (plain e.before) (plain e.after) (plain ((head[e.path]?).map ByteArray.toList))

theorem run_paths (base original resolved : WorkspaceB) (conflicts : List Path) :
    (run base original resolved conflicts).map Row.path =
    (WorkspaceDiff.entries original.toW base.toW).map WorkspaceDiff.Entry.path := by
  simp only [run, WorkspaceDiff.entriesA_eq, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split
  · rfl
  split <;> rfl


/-! Use the immutable object's written line keys and changes in the live
tree to select paths. The three trees are flattened once. Only candidate
inodes have their line graphs flattened or their text fetched. -/
structure Index where
  paths : List Path
  byPath : Std.HashMap Path (Nat × Option Tree.Kind)
  lines : Nat → Option (List (Nat × Bytes))

def index (v : ReadView) : Option Index := do
  let t ← TreeK.flatten ⟨v.tree⟩
  let files := liveFiles v.tree t
  let g := TreeK.groups v.tree
  let m := PathCache.firstMap (files.map fun (f,p) => (p, f, ModeIndex.lookup g f))
  guard (m.size == files.length)
  return ⟨files.map Prod.snd, m, v.lines⟩

/-- Outer none is an undetermined mode or body, never a deletion. -/
def observe (ix : Index) (p : Path) : Option File := do
  match ix.byPath[p]? with
  | none => return none
  | some (f,k) =>
    let mode ← k
    let ls ← ix.lines f
    return some (mode, joinLines (ls.map Prod.snd))

def selected (changed : Std.HashMap Path Unit) (a b : Index) (p : Path) : Bool :=
  a.byPath[p]? != b.byPath[p]? ||
    match b.byPath[p]? with
    | some (f,_) => changed.contains (fileKey f)
    | none => false

def checkPath (a b c : Index) (p : Path) : Row :=
  match observe a p, observe b p with
  | some x, some y =>
    match observe c p with
    | some z => compareFile p x y z
    | none => {unknown p "resolve head content or mode conflict" with intended := delta x y}
  | _, _ => unknown p "inspect conflicted base or original snapshot"

def candidates (o : CObj) (a b : Index) : List Path :=
  let changed := PathCache.firstMap (o.edits.map fun e => (e.key, ()))
  let paths := b.paths ++ a.paths.filter (fun p => !b.byPath.contains p)
  paths.filter (selected changed a b)

def checkViews (o : CObj) (base original head : ReadView) : List Row :=
  match index base, index original, index head with
  | some a, some b, some c =>
    let live := PathCache.firstMap (b.byPath.toList.map fun x => (fileKey x.2.1, ()))
    let rows := (candidates o a b).map (checkPath a b c)
    if o.edits.any (fun e => !e.key.isEmpty && !live.contains e.key) then
      unknown [] "inspect original edit with no live file" :: rows
    else if rows.isEmpty then [unknown [] "no observable file edits"]
    else rows
  | _, _, _ => [unknown [] "resolve tree conflicts before comparing file paths"]

theorem checkPath_preserved {a b c : Index} {p : Path}
    (h : (checkPath a b c p).status = .preserved) :
    ∃ x y z, observe a p = some x ∧ observe b p = some y ∧ observe c p = some z ∧
      (y = z ∨ patch x y z = true) := by
  unfold checkPath at h
  split at h
  · rename_i x y hx hy
    split at h
    · rename_i z hz
      exact ⟨x,y,z,hx,hy,hz,((preserved_iff x y z).mp h).imp_right fun w => w.2.2⟩
    · contradiction
  · contradiction

/-- A green report covers every selected path with three determined
observations, and either exact equality or the checked patch witness. -/
theorem checkViews_preserved {o : CObj} {base original head : ReadView}
    (h : allPreserved (checkViews o base original head) = true) :
    ∃ a b c, index base = some a ∧ index original = some b ∧ index head = some c ∧
      ∀ p ∈ candidates o a b,
        ∃ x y z, observe a p = some x ∧ observe b p = some y ∧ observe c p = some z ∧
          (y = z ∨ patch x y z = true) := by
  unfold checkViews at h
  split at h
  · rename_i a b c ha hb hc
    dsimp only at h
    split at h
    · simp [allPreserved, unknown] at h
    split at h
    · simp [allPreserved, unknown] at h
    refine ⟨a,b,c,ha,hb,hc,?_⟩
    intro p hp
    exact checkPath_preserved ((allPreserved_iff _).mp h |>.2 _ (List.mem_map_of_mem hp))
  · simp [allPreserved, unknown] at h

/-- The CLI appends chmod edits in a second numbered change in the same
batch. Only a direct mode-only successor can be used as the author's view.
A merged successor includes other authors' writes and is not a substitute. -/
def modeCompanion (o m : CObj) : Bool :=
  m.id == o.id + 1 && m.info.agent == o.info.agent &&
    m.info.intent == o.info.intent ++ " (file modes)" && m.deps.contains o.id &&
    !m.edits.isEmpty && m.edits.all fun
      | .tree _ (.chmod ..) => true
      | _ => false

def compareLanding (main : Array Nat) (obj : Nat → Option CObj) (snap : Nat → ReadView)
    (head : Thunk ReadView) (base : ReadView) (o : CObj) : List Row :=
  let own := fun _ : Unit => checkViews o base (snap o.id) head.get
  if !main.contains (o.id + 1) then own () else
  match obj (o.id + 1) with
  | some m =>
    if !modeCompanion o m then own ()
    else if m.deps == [o.id] then checkViews o base (snap m.id) head.get
    else unknown [] s!"inspect mode change {m.id} on multiple parents" :: own ()
  | none => [unknown [] s!"cannot inspect possible mode change {o.id + 1}"]

def report (main : Array Nat) (obj : Nat → Option CObj) (snap : Nat → ReadView)
    (head : Thunk ReadView) (n : Nat) : List Row :=
  if !main.contains n then [unknown [] s!"change {n} has not landed"] else
  match obj n with
  | none => [unknown [] s!"cannot read change {n}"]
  | some o =>
    match o.deps with
    | [] => compareLanding main obj snap head ⟨[],fun _ => none⟩ o
    | [p] =>
      if main.contains p then compareLanding main obj snap head (snap p) o
      else [unknown [] s!"missing base {p} for change {n}"]
    | _ => [unknown [] s!"inspect each parent of merge {n}"]

def fromLanding (R : Rd) (n : Nat) : List Row :=
  report R.main R.obj (readView R) (Thunk.mk fun _ => readHead R) n

/-- The mapped observations yield exactly the same report as the original
numbered snapshots and the loaded current head. -/
theorem fromLanding_eq {R : Rd} {st : FState} (hr : R.Agrees st) (hi : st.Inv) (n : Nat) :
    fromLanding R n =
      report st.main (fun i => st.changes[i]?) (fun i => ReadView.of (st.changeView i))
        (Thunk.mk fun _ => ReadView.of st.headView) n := by
  unfold fromLanding
  rw [hr.main, funext hr.obj, funext (readView_eq hr hi), readHead_eq hr hi]

#print axioms allPreserved_iff
#print axioms retained_hunks
#print axioms preserved_iff
#print axioms run_paths
#print axioms checkViews_preserved
#print axioms fromLanding_eq

end Mochi.Coord.Reconcile
