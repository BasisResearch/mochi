import Mochi.Remote.StatusBasis
import Mochi.Foot.RefreshBytes
import Mochi.Remote.Http

/-! Workspace differences reuse status's path classification and the conflict
report's checked line segments. Unchanged file bodies stay as byte arrays. -/
namespace Mochi.Remote.WorkspaceDiff
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Json

structure Entry where
  path : List String
  before : Option Bytes
  after : Option Bytes
  deriving BEq, Repr

/-- The existing status operation's changed, added and removed paths. -/
def entries (mine base : Workspace) : List Entry :=
  let (changed, added, removed) := wsDiff mine base
  (changed ++ added ++ removed).map fun p => ⟨p, base.lookup p, mine.lookup p⟩

/-- Compare complete arrays first; convert only the selected bodies. -/
def entriesA (mine base : WorkspaceB) : List Entry :=
  let (changed, added, removed) := LoadedStatus.diff mine base
  let mi := PathCache.firstMap mine
  let bi := PathCache.firstMap base
  (changed ++ added ++ removed).map fun p =>
    ⟨p, (bi[p]?).map (·.toList), (mi[p]?).map (·.toList)⟩

theorem entriesA_eq (mine base : WorkspaceB) :
    entriesA mine base = entries mine.toW base.toW := by
  simp only [entriesA, entries, LoadedStatus.diff_eq, PathCache.firstMap_get, lookup_toW]

def Entry.kind (e : Entry) : String :=
  if e.before.isNone then "added" else if e.after.isNone then "removed" else "changed"

def binary (b : Bytes) : Bool := b.contains 0 || (String.fromUTF8? b.toByteArray).isNone

def Entry.hunks (e : Entry) : String :=
  let a := e.before.getD []
  let b := e.after.getD []
  if binary a || binary b then "Binary files differ"
  else Report.hunks (splitLines a) (splitLines b)

theorem text_hunks (e : Entry)
    (h : (binary (e.before.getD []) || binary (e.after.getD [])) = false) :
    e.hunks = Report.hunks (splitLines (e.before.getD [])) (splitLines (e.after.getD [])) := by
  simp only [Entry.hunks, h, Bool.false_eq_true, ↓reduceIte]

theorem segments_before (e : Entry) :
    Report.segsOld (Report.diffSegs (splitLines (e.before.getD [])) (splitLines (e.after.getD []))) =
      splitLines (e.before.getD []) := Report.diffSegs_old _ _

theorem segments_after (e : Entry) :
    Report.segsNew (Report.diffSegs (splitLines (e.before.getD [])) (splitLines (e.after.getD []))) =
      splitLines (e.after.getD []) := Report.diffSegs_new _ _

def Entry.render (e : Entry) : String :=
  let p := pathStr e.path
  let old := if e.before.isNone then "/dev/null" else "a/" ++ p
  let new := if e.after.isNone then "/dev/null" else "b/" ++ p
  s!"diff --mochi a/{p} b/{p}\n" ++
    (if e.before.isNone then "new file\n" else if e.after.isNone then "deleted file\n" else "") ++
    s!"--- {old}\n+++ {new}\n{e.hunks}\n"

def output (json : Bool) (ws : String) (n : Nat) (es : List Entry) : String :=
  if json then String.ofList ((J.obj [
    ("ok", .bool true), ("workspace", .str (wsId ws)), ("base", .num n),
    ("clean", .bool es.isEmpty), ("files", .arr (es.map fun e => .obj [
      ("path", .str (pathStr e.path)), ("kind", .str e.kind), ("diff", .str e.hunks)])),
    ("exit", .num 0)]).enc ++ ['\n'])
  else String.join (es.map Entry.render)

/-! ## The base without downloading it

A client holds server-sent copies of numbered changes (`StatusRefs.cacheB`), and the
compact status reply names the base's files against what the client sent. Either gives
the base `diff-basis` would send, for the files that differ instead of the whole tree. -/

/-- The base a manifest lists, each file's bytes from `get`. A file `get` lacks makes
this `none`: a copy that is missing files is never taken for a base. -/
def ofRows (get : List String → Option ByteArray) : StatusRefs.Held → Option WorkspaceB
  | [] => some []
  | r :: rs => match get r.1, ofRows get rs with
    | some b, some fs => some ((r.1, b) :: fs)
    | _, _ => none

/-- Bytes from what a checkout just wrote, else from the base it was made from. -/
def overlay (delta old : WorkspaceB) : List String → Option ByteArray :=
  let d := PathCache.firstMap delta
  let o := PathCache.firstMap old
  fun p => (d[p]?).orElse fun _ => o[p]?

theorem ofRows_paths (get : List String → Option ByteArray) :
    ∀ (rows : StatusRefs.Held) (fs : WorkspaceB), ofRows get rows = some fs →
      fs.map (·.1) = rows.map (·.1)
  | [], fs, h => by simp only [ofRows, Option.some.injEq] at h; subst h; rfl
  | r :: rs, fs, h => by
    simp only [ofRows] at h
    split at h
    · next b gs _ hg => cases h; simp only [List.map_cons, ofRows_paths get rs gs hg]
    · cases h

theorem ofRows_bytes (get : List String → Option ByteArray) :
    ∀ (rows : StatusRefs.Held) (fs : WorkspaceB), ofRows get rows = some fs →
      ∀ x ∈ fs, get x.1 = some x.2
  | [], fs, h => by simp only [ofRows, Option.some.injEq] at h; subst h; simp
  | r :: rs, fs, h => by
    simp only [ofRows] at h
    split at h
    · next b gs hb hg =>
      cases h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact ofRows_bytes get rs gs hg x hx
    · cases h

/-- A held copy serves only the very change asked for, and only when it holds exactly the
files of that change's manifest. -/
def heldBase (n : Nat) (held : Option (Nat × WorkspaceB))
    (rows : Option (Nat × StatusRefs.Held)) : Option WorkspaceB :=
  match held, rows with
  | some (k, fs), some (m, rs) =>
    if k == n && m == n && fs.length == rs.length then ofRows (overlay [] fs) rs else none
  | _, _ => none

/-- The base named by a status reply's hint, against the files that were sent. -/
def hintBase (n : Nat) (sent : WorkspaceB) (hint : Option StatusRefs.Hint) : Option WorkspaceB :=
  hint.bind fun (k, refs) => if k == n then StatusRefs.unpack sent refs else none

/-- A held base has every path of the change's manifest. -/
theorem heldBase_complete (n : Nat) (k m : Nat) (fs : WorkspaceB) (rs : StatusRefs.Held)
    (gs : WorkspaceB) (h : heldBase n (some (k, fs)) (some (m, rs)) = some gs) :
    k = n ∧ m = n ∧ gs.map (·.1) = rs.map (·.1) := by
  simp only [heldBase] at h
  split at h
  · next e =>
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨e.1.1, e.1.2, ofRows_paths _ _ _ h⟩
  · cases h

/-- The hint a server packs for its base unpacks to exactly that base. -/
theorem hintBase_pack (n : Nat) (sent canonical : WorkspaceB) :
    hintBase n sent (some (n, StatusRefs.pack sent canonical)) = some canonical := by
  simp [hintBase, StatusRefs.unpack_pack]

theorem hintBase_other (n k : Nat) (sent : WorkspaceB) (r : StatusRefs.Refs) (h : k ≠ n) :
    hintBase n sent (some (k, r)) = none := by simp [hintBase, h]

/-- So the report is the one the full download gives. -/
theorem entriesA_hint (n : Nat) (mine sent canonical : WorkspaceB) :
    (hintBase n sent (some (n, StatusRefs.pack sent canonical))).map (entriesA mine) =
      some (entries mine.toW canonical.toW) := by
  rw [hintBase_pack, Option.map_some, entriesA_eq]

/-- The additive basis endpoint. Strict status dictionaries are not changed. -/
def target (method target : String) : Option Nat :=
  if method == "GET" then
    match splitPath target with
    | ["api", "cli", "diff-basis", n] => n.toNat?
    | _ => none
  else none

def basisPlan (n : Nat) (co cl : Bytes) : Plan :=
  let reply := match FState.load co cl with
    | .error e => Resp.fail e
    | .ok st =>
      if st.mainSet.contains n then
        let fs := Mochi.Foot.RefreshRd.viewFilesAnyB (Mochi.Foot.Rd.ofState st) (some n)
        .acts [.out (StatusRefs.encode StatusRefs.basisB (n, fs)).toList]
      else .fail s!"change {n} has not landed\n"
  ⟨none, [], reply⟩

theorem basisPlan_readonly (n : Nat) (co cl : Bytes) :
    (basisPlan n co cl).batch = none ∧ (basisPlan n co cl).server = [] := ⟨rfl, rfl⟩

/-- The actual endpoint payload is the original checkout-side baseline, under
the existing loaded-state invariant; no cache or path-uniqueness premise. -/
theorem basisPlan_contents (n : Nat) (co cl : Bytes) (st : FState)
    (hs : FState.load co cl = .ok st) (hm : st.mainSet.contains n = true) (I : st.Inv) :
    ∃ fs : WorkspaceB,
      (basisPlan n co cl).reply = .acts [.out (StatusRefs.encode StatusRefs.basisB (n, fs)).toList] ∧
      fs.toW = viewFilesAny st (st.changeView n) := by
  refine ⟨Mochi.Foot.RefreshRd.viewFilesAnyB (Mochi.Foot.Rd.ofState st) (some n), ?_, ?_⟩
  · simp only [basisPlan, hs, hm, ↓reduceIte]
  · exact Mochi.Foot.RefreshRd.viewFilesAnyB_eq (Mochi.Foot.ofState_agrees st) I (some n)

def basisResponse : Resp → Bytes
  | .acts [.out b] => Http.response 200 "application/octet-stream" b
  | .fail e => Http.response 409 "text/plain" e.toUTF8.toList
  | _ => Http.response 500 "text/plain" "invalid basis reply\n".toUTF8.toList

-- Exercise the actual array adapter with duplicate paths, missing paths,
-- empty bodies and arbitrary bytes; the theorem above covers all inputs.
private def checks : List WorkspaceB :=
  let pairs := [["a"], ["b"]].flatMap fun p =>
    [[], [0], [10], [255]].map fun b => (p, b.toByteArray)
  [[]] ++ pairs.map (fun x => [x]) ++ pairs.flatMap fun x => pairs.map fun y => [x,y]
#guard checks.all fun a => checks.all fun b => entriesA a b == entries a.toW b.toW

#print axioms entriesA_eq
#print axioms text_hunks
#print axioms segments_before
#print axioms segments_after
#print axioms basisPlan_readonly
#print axioms basisPlan_contents
#print axioms ofRows_bytes
#print axioms heldBase_complete
#print axioms hintBase_pack
#print axioms entriesA_hint
end Mochi.Remote.WorkspaceDiff
