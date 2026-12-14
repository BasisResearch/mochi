import Mochi.Hot.DeclReadsIndex
import Mochi.Impl.Fast.SnapshotFast

/-! One lazy line-id table per declaration file, preserving first successful paths. -/
namespace Mochi.Impl.Agent.DeclLinesCached
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

abbrev Lines := List (Nat × Bytes)
abbrev LineMap := Std.HashMap Nat Bytes
abbrev Reader := Unit → Option LineMap
abbrev Table := Std.HashMap (List String) Reader

/-- Construct the thunk before the returned closure so repeated lookups share it. -/
@[noinline] def entry (read : Nat → Option Lines) (f : Nat) (rest : Option Reader) : Reader :=
  let value := Thunk.mk fun _ => match read f with
    | some ls => some (firstMap ls)
    | none => rest.bind (fun r => r ())
  fun _ => value.get

def table (read : Nat → Option Lines) (fs : List (Nat × List String)) : Table :=
  fs.foldr (fun (f, p) m => m.insert p (entry read f m[p]?)) {}

def lookup (m : Table) (p : List String) : Option LineMap :=
  m[p]?.bind (fun r => r ())

theorem lookup_eq (read : Nat → Option Lines) (fs : List (Nat × List String)) (p : List String) :
    lookup (table read fs) p =
      (fs.findSome? fun (f, q) => if q == p then read f else none).map firstMap := by
  induction fs with
  | nil => simp [lookup, table]
  | cons x fs ih =>
    obtain ⟨f, q⟩ := x
    simp only [lookup, table, List.foldr_cons, Std.HashMap.getElem?_insert,
      List.findSome?_cons] at ih ⊢
    by_cases he : q = p
    · subst q
      simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, entry, Thunk.get]
      cases hr : read f with
      | some ls => simp
      | none => simpa [entry, Thunk.get] using ih
    · have hqp : (q == p) = false := by simp [he]
      have hpq : (p == q) = false := by simp [Ne.symm he]
      simpa only [hqp, hpq, Bool.false_eq_true, ↓reduceIte] using ih

def lineMap (m : Table) (p : List String) : LineMap := (lookup m p).getD {}

theorem lineMap_eq (v : FView) (p : List String) :
    lineMap (table v.fileLines (livePairs v)) p = firstMap (linesOfV v p) := by
  unfold lineMap linesOfV
  rw [lookup_eq]
  cases (livePairs v).findSome? (fun (f, q) => if q == p then v.fileLines f else none) <;> rfl

def stmt (m : LineMap) (d : Search.Decl) : List Nat :=
  let hasDef (x : Nat) : Bool := stmtIds.hasColEq (m[x]?.getD [])
  let pre := d.ids.takeWhile (!hasDef ·)
  pre ++ (d.ids.drop pre.length).take 1

theorem stmt_eq (ls : Lines) (d : Search.Decl) : stmt (firstMap ls) d = stmtIds ls d := by
  unfold stmt stmtIds
  simp only [firstMap_get]

def reads (v : FView) (c : Change R) (span : List String → List Nat → List Nat) : List (Nat × String) :=
  let t := Std.HashSet.ofList (touched c)
  let ds := declsV v
  let da := ds.toArray
  let byLast := Search.groupByLast da
  let written := (List.range ds.length).filter fun i =>
    ((da[i]?).map fun d => d.ids.any t.contains).getD false
  let w := Std.HashSet.ofList written
  let used := (dedupH (written.flatMap (Search.Index.usesIn da byLast))).filter fun j => !w.contains j
  let cache := table v.fileLines (livePairs v)
  (written.filterMap fun i => da[i]?.map fun d =>
    (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => da[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmt (lineMap cache e.path) e else e.ids)).map
        (·, nameStr e.name)).flatten

theorem reads_eq (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    reads v c span = declReadsIndexed v c span := by
  unfold reads declReadsIndexed
  simp only [lineMap_eq, stmt_eq]

@[csimp] theorem declReadsIndexed_eq_cached : @declReadsIndexed = @reads := by
  funext v c span
  exact (reads_eq v c span).symm

end Mochi.Impl.Agent.DeclLinesCached
