import Mochi.Foot.P4BytesRead
import Mochi.Hot.P4Array

/-! P4 on theorems that both sides changed or both added: which proofs may be
dropped and which must be left to conflict, and the cost against the rule before
it (`Before.contested`). Synthetic stores in memory; nothing is read or written.

```
smalllandprofile p4-semantics check
smalllandprofile p4-semantics bench SCENARIO none|before|after THEOREMS ITERATIONS
```

`tools/p4_semantics_bench.py` runs `bench`, one process per measurement. -/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

namespace P4Semantics

abbrev NLines := List (Nat × Bytes)
abbrev Rule := NLines → NLines → NLines → List String → List (Search.Decl × List Bytes)

/-- The rule before added theorems: statements cut at the first `:=`. -/
def Before.contested : Rule := fun lb lm lw p =>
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

/-- `p4StepB` with the rule as a parameter, so both rules run the same code around it. -/
@[noinline] def stepWith (rule : Rule) (base main : FView)
    (lb0 lm0 : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  let p := x.1
  if !Search.isLeanPath p then (x, []) else
  match linesAtL base lb0 p, linesAtL main lm0 p with
  | some lb, some lm =>
    if lb == lm then (x, []) else
    let bytes := x.2.toList
    let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
    let cs := rule lb lm lw p
    if cs.isEmpty then (x, []) else
    ((p, (joinLines (replaceDecls lw cs)).toByteArray), cs.map fun tc => (p, nameStr tc.1.name))
  | _, _ => (x, [])

@[noinline] def runWith (rule : Rule) (base main : FView) (W : WorkspaceB) :
    WorkspaceB × List (List String × String) :=
  let r := W.map (stepWith rule base main (viewLive base) (viewLive main))
  (r.map (·.1), r.flatMap (·.2))

/-! ## Histories: a base, `main` on it, and a workspace from the base -/

def file : List String := ["D.lean"]

def ws (s : String) (other : String := "x\n") : WorkspaceB := [(file, s.toUTF8), (["README"], other.toUTF8)]

structure Hist where
  st : FState
  base : ChangeId

def snap (st : FState) (W : WorkspaceB) (on : Option ChangeId) (who : String) : IO (FState × ChangeId) := do
  let .ok (s, _) := st.doSnapshotB W on who who [] | throw (IO.userError s!"{who}: snapshot failed")
  return (s, st.nextChange)

def hist (base main : WorkspaceB) : IO Hist := do
  let (s1, b) ← snap default base none "base"
  let (s2, _) ← snap s1 main none "main"
  return ⟨s2, b⟩

/-- Land `W` from the base, without P4: the head's files, `none` if one conflicts. -/
def landOn (h : Hist) (W : WorkspaceB) : IO (FState × ChangeId × Option WorkspaceB) := do
  let (s, c) ← snap h.st W (some h.base) "mine"
  let some s := s.land c | throw (IO.userError "landing failed")
  return (s, c, viewFilesB s.headView)

/-! ## Cases -/

/-- `added` stands between two theorems of the base; `last` is the second one's proof. -/
def src (added : String) (last : String := "trivial") : String :=
  "import Init\n\nnamespace D\n\ntheorem first : True := by\n  trivial\n\n" ++ added ++
    "theorem last : True := by\n  " ++ last ++ "\n\nend D\n"

def thm (stmt proof : String) : String := s!"theorem {stmt} := by\n  {proof}\n\n"

def add0 : String := "t (n : Nat) : n + 0 = n"

structure Case where
  label : String
  base : String
  main : String
  mine : String

/-- Both sides added a theorem (`a` on main, `b` in the workspace) at one place. -/
def both (label a b : String) : Case := ⟨label, src "", src a, src b⟩

/-- Merges: main's proof is kept, the workspace's other edits land, no conflict. -/
def merges : List (Case × String) := [
  (⟨"added by both, used by the workspace", src "", src (thm add0 "rfl"),
      src (thm add0 "simp") "exact (fun _ => True.intro) (t 0)"⟩,
    src (thm add0 "rfl") "exact (fun _ => True.intro) (t 0)"),
  (both "added by both, nothing else changed" (thm add0 "rfl") (thm add0 "simp"), src (thm add0 "rfl")),
  (both "added by both, the same proof" (thm add0 "rfl") (thm add0 "rfl"), src (thm add0 "rfl")),
  (both "added by both, more blank lines" (thm add0 "rfl") ("\n" ++ thm add0 "simp" ++ "\n"), src (thm add0 "rfl")),
  (both "added by both, a term proof" ("theorem " ++ add0 ++ " := rfl\n\n") (thm add0 "simp"),
    src ("theorem " ++ add0 ++ " := rfl\n\n")),
  (both "the workspace's proof is a sorry" (thm add0 "rfl") (thm add0 "sorry"), src (thm add0 "rfl")),
  (both "sorry only in a comment of main's proof" (thm add0 "rfl -- no sorry") (thm add0 "simp"),
    src (thm add0 "rfl -- no sorry")),
  (both "one doc comment, let in its prose" ("/-- We let `n` be. -/\n" ++ thm add0 "rfl")
      ("/-- We let `n` be. -/\n" ++ thm add0 "simp"), src ("/-- We let `n` be. -/\n" ++ thm add0 "rfl")),
  (both "one default argument" (thm "t (n : Nat := 0) : n = n" "rfl") (thm "t (n : Nat := 0) : n = n" "simp"),
    src (thm "t (n : Nat := 0) : n = n" "rfl")),
  (⟨"added at the end of the file", "import Init\n", "import Init\n\ntheorem e : True := by\n  trivial\n",
      "import Init\n\ntheorem e : True := by\n  simp\n"⟩, "import Init\n\ntheorem e : True := by\n  trivial\n"),
  (⟨"changed by both", src (thm add0 "sorry"), src (thm add0 "rfl"), src (thm add0 "simp") "simp"⟩,
    src (thm add0 "rfl") "simp")]

/-- Refusals: no proof is dropped and the workspace is not touched. -/
def refusals : List Case := [
  both "added: another statement" (thm "t : 1 = 1" "rfl") (thm "t : 2 = 2" "rfl"),
  both "added: differs after a default argument" (thm "t (n : Nat := 0) : n = n" "rfl")
    (thm "t (n : Nat := 0) : n + 0 = n" "rfl"),
  both "added: another default" (thm "t (n : Nat := 0) : n = n" "rfl") (thm "t (n : Nat := 1) : n = n" "rfl"),
  both "added: main's proof is a sorry" (thm add0 "sorry") (thm add0 "simp"),
  both "added: main's proof ends in sorryAx" (thm add0 "exact Lean.sorryAx _") (thm add0 "simp"),
  both "added: main's proof admits" (thm add0 "admit") (thm add0 "simp"),
  both "added: main's proof is native_decide" (thm "t : 2 = 2" "native_decide") (thm "t : 2 = 2" "rfl"),
  both "added: main's proof is decide +native" (thm "t : 2 = 2" "decide +native") (thm "t : 2 = 2" "rfl"),
  both "added: definitions" "def t : Nat := 0\n\n" "def t : Nat := 1\n\n",
  both "added: a theorem and a lemma" (thm add0 "rfl") ("lemma " ++ add0 ++ " := by\n  simp\n\n"),
  both "added: let in the statement" (thm "t : let x := 1; x = 1" "rfl") (thm "t : let x := 1; x = x" "rfl"),
  both "added: a string in the statement" (thm "t : \"a\" = \"a\"" "rfl") (thm "t : \"a\" = \"a\"" "simp"),
  both "added: a comment in the statement" ("theorem t : -- :=\n    True := by\n  trivial\n\n")
    ("theorem t : -- :=\n    True := by\n  simp\n\n"),
  both "added: proofs by equations" ("theorem t : Nat → True\n  | 0 => trivial\n  | _ => trivial\n\n")
    ("theorem t : Nat → True\n  | _ => trivial\n\n"),
  both "added: another doc comment" ("/-- One. -/\n" ++ thm add0 "rfl") ("/-- Two. -/\n" ++ thm add0 "simp"),
  both "added: an attribute line above" ("@[simp]\n" ++ thm add0 "rfl") ("@[simp]\n" ++ thm add0 "simp"),
  both "added: an attribute line in the workspace only" (thm add0 "rfl") ("@[simp]\n" ++ thm add0 "simp"),
  both "added: under a variable of the workspace" (thm "t : 1 = 1" "rfl") ("variable (n : Nat)\n\n" ++ thm "t : 1 = 1" "simp"),
  both "added: under a variable of main" ("variable (n : Nat)\n\n" ++ thm "t : 1 = 1" "rfl") (thm "t : 1 = 1" "simp"),
  both "added: another command in the block" (thm add0 "rfl") (thm add0 "simp" ++ "alias u := t\n\n"),
  both "added: two theorems at one place" (thm add0 "rfl" ++ thm "u : True" "trivial")
    (thm add0 "simp" ++ thm "u : True" "simp"),
  ⟨"added: at different places", src "", src (thm add0 "rfl"),
    "import Init\n\nnamespace D\n\n" ++ thm add0 "simp" ++ "theorem first : True := by\n  trivial\n\ntheorem last : True := by\n  trivial\n\nend D\n"⟩,
  ⟨"added: the workspace also changed the text above", src "", src (thm add0 "rfl"),
    "import Init\n\nnamespace D\n\ntheorem first : True := by\n  simp\n\n" ++ thm add0 "simp" ++
      "theorem last : True := by\n  trivial\n\nend D\n"⟩,
  ⟨"added: only by the workspace", src "", src "" "simp", src (thm add0 "simp")⟩,
  ⟨"added: main left the file alone", src "", src "", src (thm add0 "simp")⟩,
  ⟨"changed: main's proof is still a sorry", src (thm add0 "sorry"), src (thm add0 "skip; sorry"), src (thm add0 "simp")⟩,
  ⟨"changed: statements differ after a default argument", src (thm "t (n : Nat := 0) : n = n" "sorry"),
    src (thm "t (n : Nat := 0) : n + 0 = n" "rfl"), src (thm "t (n : Nat := 0) : 0 + n = n" "simp")⟩,
  ⟨"changed: another command in the block", src (thm add0 "sorry"), src (thm add0 "rfl"),
    src (thm add0 "simp" ++ "alias u := t\n\n")⟩,
  ⟨"changed: the statement", src (thm "t : 1 = 1" "sorry"), src (thm "t : 1 = 1" "rfl"), src (thm "t : 2 = 2" "rfl")⟩]

def expect (label : String) (ok : Bool) : IO Nat := do
  unless ok do IO.println s!"FAIL {label}"
  return if ok then 0 else 1

/-- P4 by every implementation, and whether they agree. -/
def planned (h : Hist) (W : WorkspaceB) : (WorkspaceB × List (List String × String)) × Bool :=
  let r := p4OnB h.st W (some h.base)
  let same := fun (q : WorkspaceB × List (List String × String)) => eqWB r.1 q.1 && r.2 == q.2
  (r, same (P4Array.run h.st W (some h.base)) && same (P4BytesRead.on (Rd.ofState h.st) W (some h.base)) &&
    same (runWith contested (h.st.changeView h.base) h.st.headView W))

def check : IO UInt32 := do
  let mut bad := 0
  for (c, want) in merges do
    let h ← hist (ws c.base) (ws c.main)
    let mine := ws c.mine "mine\n"
    let (r, agree) := planned h mine
    bad := bad + (← expect s!"{c.label}: implementations agree" agree)
    bad := bad + (← expect s!"{c.label}: one theorem of D.lean reported" (r.2.length == 1 && r.2.all (·.1 == file)))
    let (s, i, head) ← landOn h r.1
    bad := bad + (← expect s!"{c.label}: merged text" (head.any (eqWB · (mkWorkspaceB (ws want "mine\n")))))
    -- a retry of the landing is recognised, from the state it was planned on
    bad := bad + (← expect s!"{c.label}: retry recognised" (p4LandedOn s (some h.st) i (.change h.base) mine.toW))
  -- without P4 the added theorems conflict: the merge above is P4's doing
  if let (c, _) :: _ := merges then
    let h ← hist (ws c.base) (ws c.main)
    let (_, _, head) ← landOn h (ws c.mine)
    bad := bad + (← expect "control: both copies conflict without P4" head.isNone)
    let old := runWith Before.contested (h.st.changeView h.base) h.st.headView (ws c.mine)
    bad := bad + (← expect "control: the rule before leaves added theorems" old.2.isEmpty)
  for c in refusals do
    let h ← hist (ws c.base) (ws c.main)
    let mine := ws c.mine "mine\n"
    let (r, agree) := planned h mine
    bad := bad + (← expect s!"{c.label}: implementations agree" agree)
    bad := bad + (← expect s!"{c.label}: refused" (r.2.isEmpty && eqWB r.1 mine))
  IO.println s!"p4semantics: {merges.length} merges, {refusals.length} refusals, {bad} failures"
  return if bad == 0 then 0 else 1

/-! ## Cost -/

/-- A file of `n` theorems; `edit i` is the proof of the `i`th, `extra` goes in the middle. -/
def big (n : Nat) (edit : Nat → String) (extra : String := "") : String :=
  "import Init\n\nnamespace D\n\n" ++ String.join ((List.range n).map fun i =>
    (if i == n / 2 then extra else "") ++ thm s!"t{i} (a b : Nat) : a + b + {i} = b + a + {i}" (edit i)) ++ "end D\n"

/-- `main`'s file and the workspace's, over a base where every proof is `omega`. -/
def scenario (name : String) (n : Nat) : Option (String × String × String) :=
  let same := fun _ => "omega"
  let at_ := fun (k : Nat) (s : String) (i : Nat) => if i == k then s else "omega"
  let base := big n same
  match name with
  | "unchanged" => some (base, base, big n (at_ (n / 3) "simp"))
  | "apart" => some (base, big n (at_ (n / 4) "simp"), big n (at_ (3 * n / 4) "simp"))
  | "changed" => some (base, big n (at_ (n / 3) "simp [Nat.add_comm]"), big n (at_ (n / 3) "rw [Nat.add_comm a b]"))
  | "added" => some (base, big n same (thm "new : True" "trivial"), big n same (thm "new : True" "simp"))
  | _ => none

def bench (name rule : String) (n iters : Nat) : IO UInt32 := do
  let some (b, m, w) := scenario name n | throw (IO.userError s!"no scenario {name}")
  let f : Rule ← match rule with
    | "before" => pure Before.contested
    | "after" => pure contested
    | "none" => pure fun _ _ _ _ => []
    | _ => throw (IO.userError s!"no rule {rule}")
  let h ← hist (ws b) (ws m "main\n")
  let mine := ws w
  let (base, main) := (h.st.changeView h.base, h.st.headView)
  let mut times : Array Nat := #[]
  let mut dropped := 0
  let mut bytes := 0
  for _ in [0:iters] do
    let input ← IO.mkRef mine
    let t0 ← IO.monoNanosNow
    let r := runWith f base main (← input.get)
    let out ← IO.mkRef (r.1.foldl (fun k x => k + x.2.size) 0, r.2.length)
    let (k, d) ← out.get
    if k == 0 then throw (IO.userError "empty result")
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
    bytes := k
    dropped := d
  let sorted := times.qsort (· < ·)
  IO.println s!"\{\"scenario\":\"{name}\",\"rule\":\"{rule}\",\"theorems\":{n},\"median_ns\":{sorted[iters / 2]!},\"min_ns\":{sorted[0]!},\"dropped\":{dropped},\"bytes\":{bytes}}"
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | ["check"] => check
  | ["bench", name, rule, n, iters] =>
    match n.toNat?, iters.toNat? with
    | some n, some (k + 1) => bench name rule n (k + 1)
    | _, _ => throw (IO.userError "THEOREMS and ITERATIONS are numbers, ITERATIONS at least 1")
  | _ => throw (IO.userError "smalllandprofile p4-semantics check | bench SCENARIO none|before|after THEOREMS ITERATIONS")

end P4Semantics
