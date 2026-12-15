import Mochi.Git.Memo
import Mochi.Git.Store
import Mochi.Impl.CliInv

/-!
# Importing git history into a Mochi store

Each git commit becomes one Mochi change, recorded the way `mochi snapshot`
records a directory: the commit's tree, resolved and checked by `resolve`, is
flattened to a workspace (path, bytes) and handed to `Cli.doSnapshot`. The
commits are taken along first parents, oldest first, so every change lands
on main on top of the previous one.

What carries over from git: every file's path and bytes. What does not: a
Mochi workspace has no modes, so the executable bit and the symlink flag are
lost, and submodule entries (gitlinks) have no content and are left out.
Empty directories do not exist in git either.

Theorems:

* `importCommit_view`: on any store `mochi` could have built, importing a
  commit gives a store `mochi` could have built, whose main checks out to
  exactly the files of a tree that encodes to the commit's tree, object for
  object, in git's store (`resolve_sound`).
* `importHistory_view`: the same for every commit of a history import, at
  the point in the log where its change landed.
-/

namespace Mochi.Git

open Mochi.Impl Mochi.Impl.Cli

mutual
/-- The files of a node called `name` under `pre`. Gitlinks have no bytes and
are left out. -/
def nodeFiles (pre : List String) (name : String) : Node → Workspace
  | .file _ (.blob d) => [(pre ++ [name], d.data.toList)]
  | .file _ (.gitlink _) => []
  | .dir es => entriesFiles (pre ++ [name]) es

def entriesFiles (pre : List String) : List (String × Node) → Workspace
  | [] => []
  | (n, c) :: r => nodeFiles pre n c ++ entriesFiles pre r
end

mutual
/-- **The modes of a node's files** (C27-R-modes): the kind git's mode means at each path, so
`mogi import` can land what git says instead of dropping it. Gitlinks are left out, as in
`nodeFiles`. -/
def nodeModes (pre : List String) (name : String) : Node → List (List String × Tree.Kind)
  | .file m (.blob _) => [(pre ++ [name], kindOfMode m)]
  | .file _ (.gitlink _) => []
  | .dir es => entriesModes (pre ++ [name]) es

def entriesModes (pre : List String) : List (String × Node) → List (List String × Tree.Kind)
  | [] => []
  | (n, c) :: r => nodeModes pre n c ++ entriesModes pre r
end

/-- The value of the first header line starting with `key `. -/
def headerValue (key : String) (c : Headed) : Option String :=
  (c.lines.find? fun l => (ascii key ++ [0x20]).isPrefixOf l).bind fun l =>
    String.fromUTF8? (l.drop (key.length + 1)).toByteArray

/-- Import commit `c` as a change landed on main. Returns the new state, the
`mochi` actions that write it to disk, and the tree it imported. -/
def importCommitInto (H : HashFn) (fetch : Bytes → Option ByteArray) (cache : Cache) (st : State)
    (c : Bytes) : Except String (State × List Action × List (String × Node) × Cache) := do
  let some b := fetch c | throw "missing commit object"
  let some (.commit hd) := Obj.decode H.len b | throw "not a commit object"
  let some t := hd.tree | throw "commit has no tree line"
  let (es, cache) ← resolveMemo H fetch maxDepth t cache
  let W := mkWorkspace (entriesFiles [] es)
  unless wfB W do throw "tree has two entries with one name"
  let agent := (headerValue "author" hd).getD "git"
  let (st', acts) ← doSnapshot st W none agent s!"git {hexString c}" []
  pure (st', acts, es, cache)

/-- Commit `c`'s tree is `es`: it encodes to the commit's tree hash with
exactly git's objects. -/
def CommitTree (H : HashFn) (fetch : Bytes → Option ByteArray) (c : Bytes) (es : List (String × Node)) :
    Prop :=
  ∃ hd t, fetch c = some (Obj.commit hd).encode ∧ hd.tree = some t ∧
    (encodeNode H (.dir es)).1 = t ∧ ∀ p ∈ (encodeNode H (.dir es)).2, fetch p.1 = some p.2

/-- One commit: the store stays one `mochi` could have built, and main checks
out to exactly the commit's files. -/
theorem importCommit_view {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {cache cache' : Cache} {st st' : State} {c : Bytes} {acts : List Action}
    {es : List (String × Node)} (hc : cache.OK H fetch) (hb : Built st)
    (hi : importCommitInto H fetch cache st c = .ok (st', acts, es, cache')) :
    Built st' ∧ cache'.OK H fetch ∧ CommitTree H fetch c es ∧
      ∃ W, checkout st'.headView = some W ∧ ∀ x, x ∈ W ↔ x ∈ entriesFiles [] es := by
  simp only [importCommitInto, bind, Except.bind] at hi
  split at hi
  · rename_i b hfb
    split at hi
    · rename_i hd hdec
      split at hi
      · rename_i t ht
        split at hi
        · cases hi
        · rename_i ec hres
          obtain ⟨es₀, c₀⟩ := ec
          obtain ⟨⟨t1, t2, -, -⟩, hc₀⟩ := resolveMemo_sound hv hc hres
          split at hi
          · rename_i hwf
            split at hi
            · cases hi
            · rename_i sa hsnap
              obtain ⟨st₁, acts₁⟩ := sa
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
              have hwf' : wfB (mkWorkspace (entriesFiles [] es₀)) = true := by simpa using hwf
              rcases built_snapshot hb (wfB_sound hwf') _ _ [] with hcol | ⟨st'', acts'', hs, hb'', W', hW', hmem, -⟩
              · rw [hsnap] at hcol; cases hcol
              · rw [hsnap] at hs
                simp only [Except.ok.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                refine ⟨hb'', hc₀, ⟨hd, t, by rw [encode_decode hdec]; exact hfb, ht, t1, t2⟩, W', hW', ?_⟩
                intro x
                rw [hmem, mkWorkspace, List.mem_mergeSort]
          · cases hi
      · cases hi
    · cases hi
  · cases hi

/-- Import commits in order; each step records the commit, the state after
it and the tree it imported. Stops at the first failure. -/
def importHistory (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Cache → State → List Bytes →
      Except String (State × List Action × List (Bytes × State × List (String × Node)))
  | _, st, [] => pure (st, [], [])
  | cache, st, c :: cs => do
    let (st₁, a₁, es, cache) ← importCommitInto H fetch cache st c
    let (st₂, a₂, tr) ← importHistory H fetch cache st₁ cs
    pure (st₂, a₁ ++ a₂, (c, st₁, es) :: tr)

/-- Every commit of a history import: at the point where its change landed,
main checks out to exactly that commit's files. -/
theorem importHistory_view {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {st st' : State} {cs : List Bytes} {acts : List Action}
    {tr : List (Bytes × State × List (String × Node))} {cache : Cache} (hc : cache.OK H fetch)
    (hb : Built st) (hi : importHistory H fetch cache st cs = .ok (st', acts, tr)) :
    Built st' ∧ tr.map (·.1) = cs ∧
      ∀ e ∈ tr, Built e.2.1 ∧ CommitTree H fetch e.1 e.2.2 ∧
        ∃ W, checkout e.2.1.headView = some W ∧ ∀ x, x ∈ W ↔ x ∈ entriesFiles [] e.2.2 := by
  induction cs generalizing cache st st' acts tr with
  | nil =>
    simp only [importHistory, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨hb, rfl, by simp⟩
  | cons c cs ih =>
    simp only [importHistory, bind, Except.bind] at hi
    split at hi
    · cases hi
    · rename_i r₁ h₁
      obtain ⟨st₁, a₁, es, cache₁⟩ := r₁
      obtain ⟨hb₁, hc₁, hct, W, hW, hmem⟩ := importCommit_view hv hc hb h₁
      split at hi
      · cases hi
      · rename_i r₂ h₂
        obtain ⟨st₂, a₂, tr₂⟩ := r₂
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        obtain ⟨hb₂, htr, hall⟩ := ih hc₁ hb₁ h₂
        refine ⟨hb₂, by simp [htr], ?_⟩
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hb₁, hct, W, hW, hmem⟩
        · exact hall e he

/-- First parents from `c` back, oldest first, at most `n` commits. -/
def firstParents (H : HashFn) (s : Store) : Nat → Bytes → List Bytes → List Bytes
  | 0, _, acc => acc
  | n + 1, c, acc =>
    match s.commit H c with
    | some hd =>
      match hd.parents with
      | p :: _ => firstParents H s n p (c :: acc)
      | [] => c :: acc
    | none => acc

end Mochi.Git
