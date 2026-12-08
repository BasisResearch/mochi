import Mochi.Impl.WorkspaceDefs

/-!
# Self-contained land reports: line hunks

A landing that is stale or conflicted reports, besides its flags, what changed:
for each stale file it read, the hunks that turn the agent's file into
`main`'s; for each conflicted file, the hunks that turn the agent's side into
each other side. With them an agent can act on a flag without reading whole
files again.

The hunks come from a diff. The matching lines are proposed by `lcsPairs`
(untrusted, as in `snapshot`), and `segsOf` checks each proposed match, so
the hunks are right whatever the proposal:

* `segsOld_segsOf`: the kept and old parts of the segments, in order, are
  exactly the old file.
* `segsNew_segsOf`: the kept and new parts are exactly the new file.

So applying the reported hunks to the agent's file gives `main`'s file
(`render` prints each change segment with its line numbers and context).
-/

namespace Mochi.Impl.Agent.Report

open Mochi.Impl

/-- A piece of a line diff: a line both files have, or old lines replaced by
new ones. -/
inductive Seg where
  | keep (l : Bytes)
  | change (old new : List Bytes)
  deriving Repr, BEq, Inhabited

def Seg.oldPart : Seg → List Bytes
  | .keep l => [l]
  | .change o _ => o

def Seg.newPart : Seg → List Bytes
  | .keep l => [l]
  | .change _ n => n

def segsOld (ss : List Seg) : List Bytes := ss.flatMap Seg.oldPart
def segsNew (ss : List Seg) : List Bytes := ss.flatMap Seg.newPart

/-- A change segment, or nothing if both sides are empty. -/
def chg (a b : List Bytes) : List Seg := if a.isEmpty && b.isEmpty then [] else [.change a b]

theorem chg_old (a b : List Bytes) : segsOld (chg a b) = a := by
  unfold chg segsOld; split
  · rename_i h; simp only [Bool.and_eq_true, List.isEmpty_iff] at h; simp [h.1]
  · simp [Seg.oldPart]

theorem chg_new (a b : List Bytes) : segsNew (chg a b) = b := by
  unfold chg segsNew; split
  · rename_i h; simp only [Bool.and_eq_true, List.isEmpty_iff] at h; simp [h.2]
  · simp [Seg.newPart]

/-- The segments of the diff of `a` and `b`, from proposed matches `ps`
(index pairs, increasing). Each match is checked; a bad one ends the walk
with one change segment for the rest. -/
def segsOf (a b : List Bytes) : List (Nat × Nat) → List Seg
  | [] => chg a b
  | (i, j) :: rest =>
    if h : i < a.length ∧ j < b.length ∧ a[i]? = b[j]? then
      chg (a.take i) (b.take j) ++ .keep (a[i]'h.1) ::
        segsOf (a.drop (i + 1)) (b.drop (j + 1)) (rest.map fun (i', j') => (i' - i - 1, j' - j - 1))
    else chg a b
termination_by _ => a.length
decreasing_by simp only [List.length_drop]; omega

theorem segs_both : ∀ (n : Nat) (a b : List Bytes) (ps : List (Nat × Nat)), a.length = n →
    segsOld (segsOf a b ps) = a ∧ segsNew (segsOf a b ps) = b := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a b ps hn
    cases ps with
    | nil => rw [segsOf]; exact ⟨chg_old a b, chg_new a b⟩
    | cons p rest =>
      obtain ⟨i, j⟩ := p
      rw [segsOf]
      split
      · rename_i h
        obtain ⟨hi, hj, he⟩ := h
        have hab : a[i] = b[j] := by
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at he
          exact Option.some.inj he
        obtain ⟨h1, h2⟩ := ih (a.drop (i + 1)).length (by simp only [List.length_drop]; omega)
          (a.drop (i + 1)) (b.drop (j + 1)) (rest.map fun (i', j') => (i' - i - 1, j' - j - 1)) rfl
        simp only [segsOld, segsNew, List.flatMap_append, List.flatMap_cons] at h1 h2 ⊢
        rw [h1, h2, ← segsOld, ← segsNew, chg_old, chg_new]
        simp only [Seg.oldPart, Seg.newPart]
        constructor
        · simp
        · rw [hab]; simp
      · exact ⟨chg_old a b, chg_new a b⟩

theorem segsOld_segsOf (a b : List Bytes) (ps : List (Nat × Nat)) : segsOld (segsOf a b ps) = a :=
  (segs_both _ a b ps rfl).1

theorem segsNew_segsOf (a b : List Bytes) (ps : List (Nat × Nat)) : segsNew (segsOf a b ps) = b :=
  (segs_both _ a b ps rfl).2

/-- The diff of `a` and `b`, matched by `lcsPairs`. -/
def diffSegs (a b : List Bytes) : List Seg := segsOf a b (lcsPairs a b)

theorem diffSegs_old (a b : List Bytes) : segsOld (diffSegs a b) = a := segsOld_segsOf _ _ _
theorem diffSegs_new (a b : List Bytes) : segsNew (diffSegs a b) = b := segsNew_segsOf _ _ _

/-! ## Rendering (display) -/

def lineStr (l : Bytes) : String := String.fromUTF8! ⟨l.toArray⟩

/-- Unified-diff hunks of the segments, with `ctx` lines of context around
each change and at most `cap` printed lines (then a note). Line numbers are
1-based: old in the first file, new in the second. -/
def render (ctx cap : Nat) (ss : List Seg) : String := Id.run do
  let arr := ss.toArray
  -- old/new line number at the start of each segment
  let mut starts : Array (Nat × Nat) := #[]
  let mut o := 1
  let mut n := 1
  for s in arr do
    starts := starts.push (o, n)
    o := o + s.oldPart.length
    n := n + s.newPart.length
  let isChg (k : Nat) : Bool := match arr[k]? with | some (.change _ _) => true | _ => false
  -- keep segment k is shown if a change is within ctx segments of it
  let near (k : Nat) : Bool := (List.range (2 * ctx + 1)).any fun d => k + d ≥ ctx && isChg (k + d - ctx)
  let mut out : Array String := #[]
  let mut inHunk := false
  for k in [0:arr.size] do
    let s := arr[k]!
    let (ol, nl) := starts[k]!
    if isChg k || near k then
      if !inHunk then
        out := out.push s!"@@ -{ol} +{nl} @@"
        inHunk := true
      match s with
      | .keep l => out := out.push (" " ++ lineStr l)
      | .change xs ys =>
        for x in xs do out := out.push ("-" ++ lineStr x)
        for y in ys do out := out.push ("+" ++ lineStr y)
    else inHunk := false
  if out.size ≤ cap then return "\n".intercalate out.toList
  return "\n".intercalate (out.toList.take cap) ++ s!"\n... ({out.size - cap} more diff lines)"

/-- The report's hunks from file `a` to file `b`. -/
def hunks (a b : List Bytes) : String := render 2 200 (diffSegs a b)

end Mochi.Impl.Agent.Report
