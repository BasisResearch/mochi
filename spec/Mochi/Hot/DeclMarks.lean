import Mochi.Hot.DeclLinesCached

/-! Keep compact statement markers while parsing, without retaining file text. -/
namespace Mochi.Impl.Agent.DeclMarks
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

abbrev Lines := List (Nat × Bytes)
abbrev Marks := Std.HashSet Nat
abbrev Reader := Unit → Option Marks
abbrev Table := Std.HashMap (List String) Reader
abbrev Row := List Search.Decl × (List String × Reader)

/-- Erasure preserves the first occurrence even when a later duplicate has `:=`. -/
def marks (ls : Lines) : Marks :=
  ls.foldr (fun (i, b) m => if stmtIds.hasColEq b then m.insert i else m.erase i) {}

theorem marks_contains (ls : Lines) (i : Nat) :
    (marks ls).contains i = stmtIds.hasColEq ((ls.lookup i).getD []) := by
  induction ls with
  | nil => simp [marks, stmtIds.hasColEq]
  | cons e ls ih =>
    obtain ⟨j, b⟩ := e
    simp only [marks, List.foldr_cons, List.lookup_cons] at ih ⊢
    by_cases he : j = i
    · subst j
      cases hb : stmtIds.hasColEq b <;> simp [hb]
    · have hij : (i == j) = false := by simp [Ne.symm he]
      have hji : (j == i) = false := by simp [he]
      cases hb : stmtIds.hasColEq b <;> simp [hij, hji, ih]

@[noinline] def value (m : Option Marks) : Reader := fun _ => m

@[noinline] def delayed (read : Nat → Option Lines) (f : Nat) : Reader :=
  let t := Thunk.mk fun _ => (read f).map marks
  fun _ => t.get

/-- Lean-file markers are computed before returning; no text escapes the row. -/
@[noinline] def row (read : Nat → Option Lines) (f : Nat) (p : List String) : Row :=
  if Search.isLeanPath p then
    let ls := read f
    (((ls.map (Search.fileDecls p)).getD []), (p, value (ls.map marks)))
  else ([], (p, delayed read f))

theorem row_decls (read : Nat → Option Lines) (f : Nat) (p : List String) :
    (row read f p).1 =
      if Search.isLeanPath p then ((read f).map (Search.fileDecls p)).getD [] else [] := by
  unfold row
  split <;> rfl

theorem row_path (read : Nat → Option Lines) (f : Nat) (p : List String) :
    (row read f p).2.1 = p := by
  unfold row
  split <;> rfl

theorem row_read (read : Nat → Option Lines) (f : Nat) (p : List String) :
    (row read f p).2.2 () = (read f).map marks := by
  unfold row
  split <;> rfl

def rows (read : Nat → Option Lines) (fs : List (Nat × List String)) : List Row :=
  fs.map fun (f, p) => row read f p

@[noinline] def join (read : Reader) (rest : Option Reader) : Reader :=
  let t := Thunk.mk fun _ => (read ()).orElse (fun _ => rest.bind (fun r => r ()))
  fun _ => t.get

def table (rs : List Row) : Table :=
  rs.foldr (fun r m => m.insert r.2.1 (join r.2.2 m[r.2.1]?)) {}

def lookup (m : Table) (p : List String) : Option Marks := m[p]?.bind (fun r => r ())

theorem lookup_eq (read : Nat → Option Lines) (fs : List (Nat × List String)) (p : List String) :
    lookup (table (rows read fs)) p =
      (fs.findSome? fun (f, q) => if q == p then read f else none).map marks := by
  induction fs with
  | nil => simp [lookup, table, rows]
  | cons e fs ih =>
    obtain ⟨f, q⟩ := e
    simp only [lookup, table, rows, List.map_cons, List.foldr_cons, row_path,
      Std.HashMap.getElem?_insert, List.findSome?_cons] at ih ⊢
    by_cases he : q = p
    · subst q
      simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, join, Thunk.get, row_read]
      cases hr : read f with
      | some ls => simp
      | none => simpa [hr, join, Thunk.get] using ih
    · have hqp : (q == p) = false := by simp [he]
      have hpq : (p == q) = false := by simp [Ne.symm he]
      simpa only [hqp, hpq, Bool.false_eq_true, ↓reduceIte] using ih

def stmt (m : Marks) (d : Search.Decl) : List Nat :=
  let pre := d.ids.takeWhile (!m.contains ·)
  pre ++ (d.ids.drop pre.length).take 1

theorem stmt_eq (ls : Lines) (d : Search.Decl) :
    stmt (marks ls) d = DeclLinesCached.stmt (firstMap ls) d := by
  simp only [stmt, DeclLinesCached.stmt, marks_contains, firstMap_get]

theorem stmt_path_eq (v : FView) (p : List String) (d : Search.Decl) :
    stmt ((lookup (table (rows v.fileLines (livePairs v))) p).getD {}) d =
      DeclLinesCached.stmt (DeclLinesCached.lineMap
        (DeclLinesCached.table v.fileLines (livePairs v)) p) d := by
  rw [lookup_eq, DeclLinesCached.lineMap_eq]
  unfold linesOfV
  cases (livePairs v).findSome? (fun (f, q) => if q == p then v.fileLines f else none) with
  | none => exact stmt_eq [] d
  | some ls => exact stmt_eq ls d

theorem decls_eq (v : FView) :
    ((rows v.fileLines (livePairs v)).flatMap (·.1)) = declsV v := by
  simp only [rows, List.flatMap_map, row_decls, declsV]

def reads (v : FView) (c : Change R) (span : List String → List Nat → List Nat) : List (Nat × String) :=
  let t := Std.HashSet.ofList (touched c)
  let rs := rows v.fileLines (livePairs v)
  let ds := rs.flatMap (·.1)
  let da := ds.toArray
  let byLast := Search.groupByLast da
  let written := (List.range ds.length).filter fun i =>
    ((da[i]?).map fun d => d.ids.any t.contains).getD false
  let w := Std.HashSet.ofList written
  let used := (dedupH (written.flatMap (Search.Index.usesIn da byLast))).filter fun j => !w.contains j
  let cache := table rs
  (written.filterMap fun i => da[i]?.map fun d =>
    (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => da[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmt ((lookup cache e.path).getD {}) e else e.ids)).map
        (·, nameStr e.name)).flatten

theorem reads_eq (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    reads v c span = DeclLinesCached.reads v c span := by
  unfold reads DeclLinesCached.reads
  simp only [decls_eq, stmt_path_eq]

@[csimp] theorem reads_eq_marks : @DeclLinesCached.reads = @reads := by
  funext v c span
  exact (reads_eq v c span).symm

end Mochi.Impl.Agent.DeclMarks
