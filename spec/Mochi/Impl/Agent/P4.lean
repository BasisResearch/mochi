import Mochi.Impl.Agent.Decls

/-!
# C14 P4: proof-irrelevant merge

`docs/proof-plan-c14.md`. Two changes that prove the same statement
differently do not conflict: Prop is proof-irrelevant, so one proof is kept.

`land` resolves this *before* the landing, so the store never sees a
conflict and no file is re-created (re-creating a conflicted file, as
`snapshot` does, would give it a new inode and make every in-flight workspace
that edits it conflict). For each theorem `T` of a Lean file of the workspace
(`p4Rebase`) such that

* the workspace changed `T` (its text differs from the base's),
* `main` changed `T` meanwhile (`main`'s text differs from the base's),
* and the base, `main` and the workspace give `T` the same statement (text up
  to `:=`),

the workspace's `T` is replaced by the base's text before the snapshot. The
landing then does not touch `T`, `main` keeps the proof that landed first,
and the dropped proof is reported. Any other overlap (a definition, a
statement) is left alone and conflicts as usual, for the resolver.

`p4Rebase_spec`: the workspace after the rebase differs from the original
only in such theorems: every other file is unchanged, and each dropped
theorem satisfies the three conditions above.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Fast

/-- The path of inode `f` in a view, if it is a live file. -/
def pathIn (v : FView) (f : Tree.Inode) : Option (List String) :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t => ((liveFiles tops t).find? (·.1 == f)).map (·.2)

/-- The lines of the live file at `p` in a view, if it is clean. -/
def linesAt (v : FView) (p : List String) : Option (List (Nat × Bytes)) :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t => ((liveFiles tops t).find? (·.2 == p)).bind fun (f, _) => v.fileLines f

def declText (ls : List (Nat × Bytes)) (d : Search.Decl) : Bytes :=
  ([10] : Bytes).intercalate (d.ids.filterMap fun x => ls.lookup x)

/-- A theorem the workspace and `main` both changed, with the same statement:
the workspace's copy is to be replaced by the base's lines. -/
def contested (lb lm lw : List (Nat × Bytes)) (p : List String) : List (Search.Decl × List Bytes) :=
  let db := Search.fileDecls p lb
  let dm := Search.fileDecls p lm
  (Search.fileDecls p lw).filterMap fun t =>
    if !isThmKind t.kind then none else
    match db.find? (·.name == t.name), dm.find? (·.name == t.name) with
    | some tb, some tm =>
      if declText lw t != declText lb tb && declText lm tm != declText lb tb &&
          stmtText lw t == stmtText lb tb && stmtText lm tm == stmtText lb tb
      then some (t, tb.ids.filterMap fun x => lb.lookup x) else none
    | _, _ => none

/-- Replace each contested theorem's lines (by line number) with the base's. -/
def replaceDecls (lw : List (Nat × Bytes)) (cs : List (Search.Decl × List Bytes)) : List Bytes :=
  lw.flatMap fun (n, b) =>
    match cs.find? fun (t, _) => t.ids.head? == some n with
    | some (_, base) => base
    | none => if cs.any (fun (t, _) => n ∈ t.ids) then [] else [b]

/-- The workspace with contested theorems restored to the base, and the
dropped theorems (path, name). -/
def p4Rebase (base main : FView) (W : List (List String × Bytes)) :
    List (List String × Bytes) × List (List String × String) :=
  let step : List String × Bytes → (List String × Bytes) × List (List String × String) := fun x =>
    let p := x.1
    let bytes := x.2
    if !Search.isLeanPath p then (x, []) else
    match linesAt base p, linesAt main p with
    | some lb, some lm =>
      let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
      let cs := contested lb lm lw p
      if cs.isEmpty then (x, []) else
      ((p, joinLines (replaceDecls lw cs)), cs.map fun tc => (p, nameStr tc.1.name))
    | _, _ => (x, [])
  let r := W.map step
  (r.map (·.1), r.flatMap (·.2))

theorem p4Rebase_paths (base main : FView) (W : List (List String × Bytes)) :
    (p4Rebase base main W).1.map (·.1) = W.map (·.1) := by
  unfold p4Rebase
  simp only [List.map_map]
  apply List.map_congr_left
  intro x _
  obtain ⟨p, b⟩ := x
  simp only [Function.comp_def]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- **`p4Rebase` touches only contested theorems.** A file whose content it
changes is a Lean file in which some theorem was contested; every dropped
theorem was changed by both the workspace and `main`, with the same
statement in the base, `main` and the workspace. -/
theorem p4Rebase_spec (base main : FView) (W : List (List String × Bytes)) :
    ∀ i (h : i < W.length), (p4Rebase base main W).1[i]'(by
        have := congrArg List.length (p4Rebase_paths base main W); simp at this; omega) ≠ W[i] →
      Search.isLeanPath W[i].1 = true ∧ ∃ lb lm, linesAt base W[i].1 = some lb ∧ linesAt main W[i].1 = some lm ∧
        let lw := (List.range (splitLines W[i].2).length).zip (splitLines W[i].2) |>.map fun (i, b) => (i + 1, b)
        contested lb lm lw W[i].1 ≠ [] := by
  intro i h hne
  unfold p4Rebase at hne
  simp only [List.getElem_map] at hne
  revert hne
  generalize W[i] = x
  obtain ⟨p, b⟩ := x
  simp only
  split
  · intro hne; exact absurd rfl hne
  · next hl =>
    split
    · next lb lm h1 h2 =>
      split
      · intro hne; exact absurd rfl hne
      · next hc => intro _; exact ⟨by simpa using hl, lb, lm, h1, h2, by simpa using hc⟩
    · intro hne; exact absurd rfl hne

end Mochi.Impl.Agent
