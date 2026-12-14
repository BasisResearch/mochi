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
end Mochi.Remote.WorkspaceDiff
