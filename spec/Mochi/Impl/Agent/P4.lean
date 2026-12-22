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
* the base, `main` and the workspace give `T` the same statement (`stmtSig`),
* and `main`'s proof has no `sorry` or other escape (`strong`),

the workspace's `T` is replaced by the base's text before the snapshot. The
landing then does not touch `T`, `main` keeps the proof that landed first,
and the dropped proof is reported. Any other overlap (a definition, a
statement) is left alone and conflicts as usual, for the resolver.

**Theorems the base does not have.** When the workspace and `main` each *added*
`T`, there is no base text to restore, so the workspace's copy is deleted
(`addedHunk`), under one more condition: up to `T`, both files are the base's
text, cut at the same line, and the base's next line follows the workspace's
copy. `T` then has the same text at the same place of the same file whichever
copy is kept, and everything the workspace wrote after `T` is still after it.

**Statements are compared as text, and only when the text is understood.**
`stmtSig` gives up (so nothing is dropped, and the landing conflicts as usual)
on a statement whose end it cannot find for certain: see `stmtSplit`. A block
that holds anything besides the theorem (`alias` after it, say: `fileDecls`
counts a line it does not know as part of the declaration) is refused too,
because dropping the block would drop that line. Notation that puts a bare `:=`
inside a statement, outside brackets, is not detected.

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

/-! ### When two copies state the same theorem -/

/-- Split a theorem's text at the `:=` that ends its statement: the statement,
the statement's code (comments blanked), and the proof. The arguments are the
block-comment depth, the bracket depth, and the two results so far, reversed.

A `:=` inside brackets (`(n : Nat := 0)`, `(f (x := 1))`) does not end the
statement. `none` when that is not certain from the text: a string, a character
literal, a `«name»` or a line comment in the statement, an unmatched closing
bracket, or no such `:=` (a proof by equations). -/
def stmtSplit : Nat → Nat → Bytes → Bytes → Bytes → Option (Bytes × Bytes × Bytes)
  | _, _, _, _, [] => none
  | c + 1, d, raw, code, 45 :: 47 :: r => stmtSplit c d (47 :: 45 :: raw) code r
  | c + 1, d, raw, code, 47 :: 45 :: r => stmtSplit (c + 2) d (45 :: 47 :: raw) code r
  | c + 1, d, raw, code, x :: r => stmtSplit (c + 1) d (x :: raw) code r
  | 0, d, raw, code, 47 :: 45 :: r => stmtSplit 1 d (45 :: 47 :: raw) (32 :: code) r
  | 0, _, _, _, 45 :: 45 :: _ => none
  | 0, _, _, _, 0xC2 :: 0xAB :: _ => none
  | 0, 0, raw, code, 58 :: 61 :: r => some (raw.reverse, code.reverse, r)
  | 0, d, raw, code, x :: r =>
    if x == 34 || (x == 39 && !(code.head?.any fun c => Search.isAsciiIdent c || 0x80 ≤ c)) then none
    else if x == 40 || x == 91 || x == 123 then stmtSplit 0 (d + 1) (x :: raw) (x :: code) r
    else if x == 41 || x == 93 || x == 125 then
      if d == 0 then none else stmtSplit 0 (d - 1) (x :: raw) (x :: code) r
    else stmtSplit 0 d (x :: raw) (x :: code) r

/-- No line after the first starts at column 0: the text is one command. -/
def oneCommand : Bytes → Bool
  | 10 :: x :: r => (Search.isBlank x || x == 10) && oneCommand (x :: r)
  | _ :: r => oneCommand r
  | [] => true

/-- Words that bring their own `:=` into a term outside brackets. -/
def bindWords : List String := ["let", "letI", "let_fun", "let_delayed", "have", "haveI", "suffices", "do"]

/-- The text of a theorem's statement, its doc comment included, if it is
certain where the statement ends and that the block is the theorem alone. -/
def stmtSig (ls : List (Nat × Bytes)) (d : Search.Decl) : Option Bytes :=
  match stmtSplit 0 0 [] [] (declText ls d) with
  | some (raw, code, proof) =>
    let code := code.dropWhile fun c => Search.isBlank c || c == 10
    if (Search.tokens code).any (·.any bindWords.contains) || !oneCommand code || !oneCommand proof then none
    else some raw
  | none => none

/-- Both statements are understood, and they are the same text. -/
def sameStmt (la : List (Nat × Bytes)) (a : Search.Decl) (lb : List (Nat × Bytes)) (b : Search.Decl) : Bool :=
  match stmtSig la a, stmtSig lb b with
  | some x, some y => x == y
  | _, _ => false

/-- Words by which a proof is not a kernel-checked proof of its statement. -/
def weakWords : List String := ["sorry", "sorryAx", "admit", "stop", "native_decide", "native"]

/-- The declaration mentions none of `weakWords` (comments and strings aside),
so its proof may be kept in place of another. -/
def strong (d : Search.Decl) : Bool := !d.toks.any (·.any weakWords.contains)

/-! ### A theorem both sides added -/

def blankLine (l : Nat × Bytes) : Bool := l.2.all Search.isBlank

/-- The lines before declaration `d`. -/
def linesBefore (ls : List (Nat × Bytes)) (d : Search.Decl) : List (Nat × Bytes) :=
  ls.takeWhile fun l => some l.1 != d.ids.head?

/-- How many leading lines have the same text. -/
def commonText : List (Nat × Bytes) → List (Nat × Bytes) → Nat
  | a :: as, b :: bs => if a.2 == b.2 then commonText as bs + 1 else 0
  | _, _ => 0

/-- The lines from the base's next line `next` on, past blank lines only. -/
def resumeAt (next : Option Bytes) : List (Nat × Bytes) → Option (List (Nat × Bytes))
  | [] => if next.isNone then some [] else none
  | l :: r => if next == some l.2 then some (l :: r) else if blankLine l then resumeAt next r else none

/-- The workspace's lines to delete for `t`, which `main` added too (as `tm`):
`t` and the blank lines around it that the base does not have. `none` unless
both files are the base's text up to the same line, then blank lines, then the
theorem, and the workspace goes on with the base's next line. -/
def addedHunk (lb lm lw : List (Nat × Bytes)) (tm t : Search.Decl) : Option (List Nat) :=
  let g := commonText (linesBefore lw t) lb
  if commonText (linesBefore lm tm) lb == g && ((linesBefore lw t).drop g).all blankLine &&
      ((linesBefore lm tm).drop g).all blankLine then
    (resumeAt (lb[g]?.map (·.2)) (lw.drop ((linesBefore lw t).length + t.ids.length))).map fun r =>
      ((lw.drop g).take (lw.length - g - r.length)).map (·.1)
  else none

/-- A theorem the workspace and `main` both changed, or both added, with the
same statement, `main`'s proof being `strong`: the workspace's lines (the
declaration's `ids`) are to be replaced by the base's, which are none for an
added theorem. -/
def contested (lb lm lw : List (Nat × Bytes)) (p : List String) : List (Search.Decl × List Bytes) :=
  let db := Search.fileDecls p lb
  let dm := Search.fileDecls p lm
  (Search.fileDecls p lw).filterMap fun t =>
    if !isThmKind t.kind then none else
    match db.find? (·.name == t.name), dm.find? (·.name == t.name) with
    | some tb, some tm =>
      if declText lw t != declText lb tb && declText lm tm != declText lb tb &&
          sameStmt lw t lb tb && sameStmt lw t lm tm && strong tm
      then some (t, tb.ids.filterMap fun x => lb.lookup x) else none
    | none, some tm =>
      if sameStmt lw t lm tm && strong tm then
        (addedHunk lb lm lw tm t).map fun ids => ({ t with ids := ids }, [])
      else none
    | _, _ => none

/-- **What a dropped proof is dropped for.** Every contested entry is a theorem
of the workspace for which `main` has a declaration of the same name, with the
same statement and a proof without `weakWords`. -/
theorem contested_spec {lb lm lw : List (Nat × Bytes)} {p : List String} {x : Search.Decl × List Bytes}
    (hx : x ∈ contested lb lm lw p) :
    ∃ t ∈ Search.fileDecls p lw, ∃ tm ∈ Search.fileDecls p lm,
      x.1.name = t.name ∧ tm.name = t.name ∧ isThmKind t.kind = true ∧
        sameStmt lw t lm tm = true ∧ strong tm = true := by
  unfold contested at hx
  try dsimp only at hx
  obtain ⟨t, ht, hf⟩ := List.mem_filterMap.1 hx
  try dsimp only at hf
  split at hf
  · cases hf
  · next hk =>
    have hk' : isThmKind t.kind = true := by simpa using hk
    split at hf
    · next tb tm _ hm =>
      split at hf
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        cases hf
        exact ⟨t, ht, tm, List.mem_of_find?_eq_some hm, rfl, by simpa using List.find?_some hm, hk',
          hc.1.2, hc.2⟩
      · cases hf
    · next tm _ hm =>
      split at hf
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨ids, _, rfl⟩ := Option.map_eq_some_iff.1 hf
        exact ⟨t, ht, tm, List.mem_of_find?_eq_some hm, rfl, by simpa using List.find?_some hm, hk',
          hc.1, hc.2⟩
      · cases hf
    · cases hf

theorem commonText_take : ∀ as bs : List (Nat × Bytes),
    (as.take (commonText as bs)).map (·.2) = (bs.take (commonText as bs)).map (·.2)
  | [], _ => by simp [commonText]
  | _ :: _, [] => by simp [commonText]
  | a :: as, b :: bs => by
    unfold commonText
    split
    · next h =>
      have h' : a.2 = b.2 := by simpa using h
      simp only [List.take_succ_cons, List.map_cons, h', commonText_take as bs]
    · simp

/-- **An added theorem is dropped only in the same context.** Before the
theorem, the workspace's file and `main`'s are both the first `g` lines of the
base, as text, and then blank lines. -/
theorem addedHunk_context {lb lm lw : List (Nat × Bytes)} {tm t : Search.Decl} {ids : List Nat}
    (h : addedHunk lb lm lw tm t = some ids) :
    ∃ g, ((linesBefore lw t).take g).map (·.2) = (lb.take g).map (·.2) ∧
      ((linesBefore lm tm).take g).map (·.2) = (lb.take g).map (·.2) ∧
      ((linesBefore lw t).drop g).all blankLine = true ∧
      ((linesBefore lm tm).drop g).all blankLine = true := by
  unfold addedHunk at h
  try dsimp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨commonText (linesBefore lw t) lb, commonText_take _ _, ?_, hc.1.2, hc.2⟩
    rw [← hc.1.1]
    exact commonText_take _ _
  · cases h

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

/-! ### The same, with each view's tree flattened once

`p4Rebase` finds each Lean file's lines with `linesAt`, which flattens the
view's whole tree again for every file, in both views, and then parses three
versions of every Lean file. `p4RebaseF` flattens each tree once (`viewLive`,
`linesAtL_eq`) and skips a file whose lines `main` did not change since the
base: no theorem of it is contested then (`contested_same`). `p4RebaseF_eq`:
the same result; compiled code runs it (`@[csimp]`). -/

/-- The live files of a view's tree, if it flattens. -/
def viewLive (v : FView) : Option (List (Tree.Inode × List String)) :=
  let tops := (v.get treePath).treeOps.toList
  (TreeK.flatten ⟨tops⟩).map (liveFiles tops)

/-- `linesAt`, from the view's live files. -/
def linesAtL (v : FView) (lf : Option (List (Tree.Inode × List String))) (p : List String) :
    Option (List (Nat × Bytes)) :=
  lf.bind fun lf => (lf.find? (·.2 == p)).bind fun (f, _) => v.fileLines f

theorem linesAtL_eq (v : FView) (p : List String) : linesAtL v (viewLive v) p = linesAt v p := by
  unfold linesAtL viewLive linesAt
  simp only []
  cases TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ <;> rfl

/-- `main` left the file as the base had it: no theorem is contested. -/
theorem contested_same (lb lw : List (Nat × Bytes)) (p : List String) : contested lb lb lw p = [] := by
  unfold contested
  rw [List.filterMap_eq_nil_iff]
  intro t _
  split
  · rfl
  · cases (Search.fileDecls p lb).find? (·.name == t.name) with
    | none => rfl
    | some tb => simp

/-- One file of `p4Rebase`. -/
def p4Step (base main : FView) (x : List String × Bytes) : (List String × Bytes) × List (List String × String) :=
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

/-- One file, from the live files `lb0`, `lm0`, skipping a file `main` did not change. -/
def p4StepF (base main : FView) (lb0 lm0 : Option (List (Tree.Inode × List String))) (x : List String × Bytes) :
    (List String × Bytes) × List (List String × String) :=
  let p := x.1
  let bytes := x.2
  if !Search.isLeanPath p then (x, []) else
  match linesAtL base lb0 p, linesAtL main lm0 p with
  | some lb, some lm =>
    if lb == lm then (x, []) else
    let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
    let cs := contested lb lm lw p
    if cs.isEmpty then (x, []) else
    ((p, joinLines (replaceDecls lw cs)), cs.map fun tc => (p, nameStr tc.1.name))
  | _, _ => (x, [])

def p4RebaseF (base main : FView) (W : List (List String × Bytes)) :
    List (List String × Bytes) × List (List String × String) :=
  let lb0 := viewLive base
  let lm0 := viewLive main
  let r := W.map (p4StepF base main lb0 lm0)
  (r.map (·.1), r.flatMap (·.2))

theorem p4StepF_eq (base main : FView) (x : List String × Bytes) :
    p4StepF base main (viewLive base) (viewLive main) x = p4Step base main x := by
  unfold p4StepF p4Step
  simp only [linesAtL_eq]
  split
  · rfl
  · split
    · next lb lm _ _ =>
      by_cases h : (lb == lm) = true
      · have e : lb = lm := eq_of_beq h
        subst e
        simp only [h, ↓reduceIte, contested_same, List.isEmpty_nil]
      · simp only [h]; rfl
    · rfl

theorem p4Rebase_step (base main : FView) (W : List (List String × Bytes)) :
    p4Rebase base main W = ((W.map (p4Step base main)).map (·.1), (W.map (p4Step base main)).flatMap (·.2)) := rfl

theorem p4RebaseF_eq (base main : FView) (W : List (List String × Bytes)) :
    p4RebaseF base main W = p4Rebase base main W := by
  rw [p4Rebase_step]
  unfold p4RebaseF
  have : p4StepF base main (viewLive base) (viewLive main) = p4Step base main := funext (p4StepF_eq base main)
  simp only [this]

@[csimp] theorem p4Rebase_eq_F : @p4Rebase = @p4RebaseF := by
  funext base main W; exact (p4RebaseF_eq base main W).symm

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
changes is a Lean file in which some theorem was contested: changed or added by
both the workspace and `main`, with the same statement (`contested_spec`). -/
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
