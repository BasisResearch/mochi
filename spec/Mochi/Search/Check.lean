import Mochi.Search.Index

/-!
# Brute-force check of the index against the specification

Random sources (Lean-like files over a small name pool, with namespaces,
sections, opens, comments and `sorry`; changes with overlapping inserts),
and for every query a direct reading of its specification in `Spec.lean`:
`Uses` by scanning every token against every declaration, `DependsOn` by
iterating `Uses` to a fixpoint, `Produced` by `firstProducer`. Run with
`lake env lean Mochi/Search/Check.lean`; it prints the number of mismatches
(expected `0`). Evidence for the statements in `Proof.lean`, not part of
any binary.
-/

namespace Mochi.Search.Check

open Mochi.Search

/-- A linear congruential generator. -/
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def pick {α} (s : Nat) (l : List α) (d : α) : α := l[(s / 65536) % (max l.length 1)]?.getD d

def pool : List String := ["foo", "bar", "baz", "A.foo", "B.bar", "qux", "h", "A", "B", "sorry", "x"]

def genLine (s : Nat) : String × Nat :=
  let s1 := next s; let s2 := next s1; let s3 := next s2; let s4 := next s3; let s5 := next s4
  let kind := (s1 / 65536) % 12
  let n := pick s2 ["foo", "bar", "baz", "qux", "A.foo", "_root_.top", "x"] "foo"
  let t1 := pick s3 pool "foo"
  let t2 := pick s4 pool "bar"
  let line := match kind with
    | 0 => s!"def {n} : Nat := {t1} {t2}"
    | 1 => s!"theorem {n} : {t1} = {t2} := by"
    | 2 => s!"  exact {t1} -- {t2}"
    | 3 => s!"  simp [{t1}, \"{t2}\"]"
    | 4 => s!"namespace {pick s5 ["A", "B", "A.B"] "A"}"
    | 5 => "end"
    | 6 => s!"open {pick s5 ["A", "B"] "A"}"
    | 7 => s!"/-- doc {t1} -/"
    | 8 => ""
    | 9 => "section"
    | 10 => s!"@[simp] private lemma {n} (h : {t1}) : ⟨{t2}⟩ := sorry"
    | _ => s!"instance ({t1} : Nat) : {t2} := ⟨⟩"
  (line, s5)

def genFile (s : Nat) (k : Nat) (id0 : Nat) : List (Nat × Bytes) × Nat :=
  (List.range k).foldl (fun (acc, s) i =>
    let (l, s) := genLine s
    (acc ++ [(id0 + i, l.toUTF8.toList)], s)) ([], s) |>.1 |> fun ls => (ls, next (s + k))

def genSource (s : Nat) : Source :=
  let (f1, s) := genFile s 14 100
  let (f2, s) := genFile s 12 200
  let (f3, s) := genFile s 6 300
  let changes := (List.range 4).map fun c =>
    let s' := next (s + c)
    ⟨c + 1, ⟨s!"agent{c}", ""⟩, ((List.range 30).filter fun x => (next (s' + x) / 65536) % 3 == 0).map
      (· + 100 + 50 * (c % 2))⟩
  ⟨changes, [(["a.lean"], f1), (["d", "b.lean"], f2), (["c.txt"], f3)]⟩

/-! ## The specification, read directly -/

def usesB (src : Source) (i j : Nat) : Bool :=
  i != j && match src.decls[i]?, src.decls[j]? with
    | some d, some e => d.toks.any fun t => decide (Resolves d t e.name)
    | _, _ => false

def depsB (src : Source) (i : Nat) : List Nat :=
  let n := src.decls.length
  let step (r : List Nat) : List Nat :=
    (List.range n).filter fun j => usesB src i j || r.any fun k => usesB src k j
  let r := (List.range (n + 1)).foldl (fun r _ => step r) []
  r

def mismatches (src : Source) : List String :=
  let ix := Index.build src
  let n := src.decls.length
  let ids := (List.range 400)
  let who := ids.filterMap fun x =>
    let w := ix.who x
    let f := firstProducer src x
    if w.map (fun p => (p.1, p.2.agent)) == f.map (fun c => (c.id, c.info.agent)) then none
    else some s!"who {x}"
  let uses := (List.range (n + 1)).flatMap fun i => (List.range (n + 1)).filterMap fun j =>
    if (ix.uses i).contains j == usesB src i j && (ix.usedBy j).contains i == usesB src i j then none
    else some s!"uses {i} {j}"
  let deps := (List.range (n + 1)).flatMap fun i =>
    let d := depsB src i
    (List.range (n + 1)).filterMap fun j =>
      if (ix.deps i).contains j == d.contains j && (ix.dependents j).contains i == d.contains j then none
      else some s!"deps {i} {j}"
  let qs : List Name := [["foo"], ["A", "foo"], ["bar"], ["top"], ["B"], ["x"], ["A", "B", "foo"]]
  let defs := qs.filterMap fun q =>
    let spec := (List.range n).filter fun i => match src.decls[i]? with
      | some d => decide (Matches q d) | none => false
    if (ix.defs q).mergeSort (· ≤ ·) == spec then none else some s!"defs {q}"
  let sorr := if ix.sorries == (List.range n).filter (fun i => match src.decls[i]? with
      | some d => decide (HasSorry d) | none => false) then [] else ["sorries"]
  let blame := src.files.filterMap fun f =>
    let strip (l : List (Nat × Bytes × Option (ChangeId × Meta))) := l.map fun (x, t, w) => (x, t, w.map (fun p : ChangeId × Meta => p.1))
    if (ix.blame f.1).map strip == some (f.2.map fun (x, t) => (x, t, (firstProducer src x).map (fun c : ChangeRec => c.id)))
    then none else some "blame"
  who ++ uses ++ deps ++ defs ++ sorr ++ blame

/-- How many declarations and use edges the random sources had (so the check
is not vacuous), and the mismatches. -/
def run (k : Nat) : Nat × Nat × List String :=
  (List.range k).foldl (fun (nd, ne, bad) s =>
    let src := genSource (next (s + 7))
    let n := src.decls.length
    let e := ((List.range n).flatMap fun i => (List.range n).filter (usesB src i)).length
    (nd + n, ne + e, bad ++ (mismatches src).map (s!"seed {s}: " ++ ·))) (0, 0, [])

#eval let (nd, ne, bad) := run 300; (nd, ne, bad.length, bad.take 5)

end Mochi.Search.Check
