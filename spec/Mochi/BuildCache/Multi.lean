import Mochi.BuildCache.Core

/-!
# Multi-Lean build cache (C29): toolchains, dependency packages, a disk budget

C15a's cache, extended so Lean projects on different toolchains share one machine
without filling its disk (`docs/multi-lean.md`). Everything here is pure; the shell
(`Mochi.Shell.BuildCache`, `Mochi.Shell.Toolchains`) reads files, runs `lean --githash`
and deletes what these functions say to. Proofs: `Mochi.BuildCache.MultiProof`.

* **Toolchains.** Every build step records the pseudo-input `@toolchain`: the git hash
  of the Lean that built it (`lean --githash`, run in the package). `withToolchain` adds
  it to C15a's `units`, so an entry built by one Lean is never `Valid` in a workspace
  that runs another, whatever its `lean-toolchain` file says (`get_toolchain_sep`).
* **Dependency packages** (Mathlib and the like, under `.lake/packages/P`): one step per
  package (`pkgSteps`), recording the toolchain, the platform and the git revision of
  every package the manifest pins; its outputs are the package's `.lake/build`, recorded
  under `@pkg/P/`. Files are blobs by SHA-256, so a file that is byte-identical across
  toolchains, packages or projects is stored once.
* **A disk budget** (`gc`): keep the most recently used entries whose blobs fit the
  budget, after the pinned ones; then drop every entry whose deps were dropped, so the
  index stays `Ordered`; keep exactly the blobs counted. The same least-recently-used
  selection removes unused toolchains (`toolchainGc`).
* **Tools per toolchain** (`pickFor`): `leanfacts` reads `.olean` files, which only the
  Lean that wrote them can read, so `mochi land` runs the `leanfacts` built for the
  workspace's toolchain, or none.
-/

namespace Mochi.BuildCache

open Std

/-! ## Toolchains -/

/-- The pseudo-input naming the Lean that built a step (its `lean --githash`). -/
def toolchainIn : String := "@toolchain"

/-- The steps of a workspace whose Lean is `tc`: each also records `@toolchain`. -/
def withToolchain (tc : String) (us : List Step) : List Step :=
  us.map fun u => { u with ins := (toolchainIn, tc) :: u.ins }

/-! ## Dependency packages -/

/-- The pseudo-input for the revision of manifest package `n` that the workspace has
checked out (its `git rev-parse HEAD`). -/
def pinIn (n : String) : String := "@pin/" ++ n

/-- Where package `p`'s outputs live in the cache's paths (the shell maps `@pkg/P/X`
to `.lake/packages/P/.lake/build/X`). -/
def pkgPrefix (p : String) : String := "@pkg/" ++ p ++ "/"

/-- One step per package with outputs: the toolchain, the package's own pin (first, so
that each package's key differs: a key hashes only inputs and deps), the platform and
every pin are its inputs; the package's build outputs, under `pkgPrefix`, its outputs. -/
def pkgSteps (tc plat : String) (pins : List (String × String))
    (pkgs : List (String × List (String × String))) : List Step :=
  pkgs.filterMap fun (p, os) =>
    if os.isEmpty then none else
    some { name := "@pkg:" ++ p
           ins := (toolchainIn, tc) :: (pinIn p, (pins.lookup p).getD "") :: ("@platform", plat) ::
             pins.map (fun (n, r) => (pinIn n, r))
           deps := []
           outs := os.map fun (q, h) => (pkgPrefix p ++ q, h) }

/-! ## Tools built per toolchain -/

/-- The entries `get` considers in a workspace whose Lean is known: only those recorded
under some toolchain. An entry with no `@toolchain` input (recorded before C29) names no
Lean, so `Valid` alone would accept it under any Lean; here it is never used. -/
def tcOnly (idx : Index) : Index := idx.filter fun r => r.2.ins.any (fun x => x.1 == toolchainIn)

/-- `get`'s plan: over `tcOnly` when the workspace's Lean is known, else over everything. -/
def tcPlan (ws : WS) (idx : Index) : HashSet String × List (String × String) :=
  if (ws toolchainIn).isSome then plan ws (tcOnly idx) else plan ws idx

/-- The tool built for toolchain `tc`, from (toolchain, path) pairs; none if there is no
such build. -/
def pickFor (tc : String) (built : List (String × String)) : Option String := built.lookup tc

/-! ## Least recently used selection -/

/-- Take items from the front while the running cost stays within budget; stop at the
first that does not fit. Returns (kept, the rest, final state). -/
def takeFit {α σ : Type} (add : σ → α → σ) (val : σ → Nat) (budget : Nat) :
    σ → List α → List α × List α × σ
  | s, [] => ([], [], s)
  | s, x :: xs =>
    if val (add s x) ≤ budget then
      let r := takeFit add val budget (add s x) xs
      (x :: r.1, r.2.1, r.2.2)
    else ([], x :: xs, s)

/-- Keep every pinned item (counted first), then the unpinned ones most recently used
first while they fit. Returns (kept, evicted, final state). -/
def lruSelect {α σ : Type} (used : α → Nat) (pinned : α → Bool) (add : σ → α → σ)
    (val : σ → Nat) (budget : Nat) (s0 : σ) (xs : List α) : List α × List α × σ :=
  let pin := xs.filter pinned
  let rest := (xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a)
  let r := takeFit add val budget (pin.foldl add s0) rest
  (pin ++ r.1, r.2.1, r.2.2)

/-! ## The build cache's budget -/

/-- Blob accounting: the blobs counted (each once, `seen`), and their total size. -/
structure Acct where
  seen : HashSet String := {}
  blobs : List String := []
  total : Nat := 0

def Acct.addBlob (size : String → Nat) (a : Acct) (h : String) : Acct :=
  if a.seen.contains h then a else ⟨a.seen.insert h, h :: a.blobs, a.total + size h⟩

/-- Count a record's output blobs. -/
def Acct.add (size : String → Nat) (a : Acct) (r : String × Entry) : Acct :=
  (r.2.outs.map (·.2)).foldl (Acct.addBlob size) a

/-- Each key's first record (what the key means), in index order. -/
def firsts : Index → HashSet String → Index
  | [], _ => []
  | (k, e) :: rest, seen =>
    if seen.contains k then firsts rest seen else (k, e) :: firsts rest (seen.insert k)

/-- One pass in index order: keep a key's first record if it is selected and every dep
is a key already kept. -/
def close (sel : HashSet String) : Index → HashSet String → HashSet String → Index → Index
  | [], _, _, out => out
  | (k, e) :: rest, seen, kept, out =>
    if seen.contains k then close sel rest seen kept out
    else if sel.contains k && e.deps.all kept.contains then
      close sel rest (seen.insert k) (kept.insert k) (out ++ [(k, e)])
    else close sel rest (seen.insert k) kept out

/-- What `gc` is told: when each key was last used, each blob's size, the pinned keys
(e.g. used in the last day), and the budget in bytes. -/
structure GcIn where
  used : String → Nat
  size : String → Nat
  pinned : String → Bool
  budget : Nat

/-- The records selected (pinned, then most recently used while their blobs fit). -/
def gcSelect (g : GcIn) (idx : Index) : List (String × Entry) × List (String × Entry) × Acct :=
  lruSelect (fun r => g.used r.1) (fun r => g.pinned r.1) (Acct.add g.size) (·.total) g.budget {}
    (firsts idx {})

/-- `mochi build-cache gc`: the new index, and the blobs to keep (every other blob is
deleted). -/
def gc (g : GcIn) (idx : Index) : Index × List String :=
  let s := gcSelect g idx
  (close (HashSet.ofList (s.1.map (·.1))) idx {} {} [], s.2.2.blobs)

/-! ## Toolchains' budget -/

structure Toolchain where
  name : String
  size : Nat
  used : Nat
  /-- named by a workspace's `lean-toolchain`, or Mochi's own pin -/
  inUse : Bool
deriving Repr, DecidableEq

/-- `mochi toolchain gc`: (kept, removed). -/
def toolchainGc (budget : Nat) (ts : List Toolchain) : List Toolchain × List Toolchain :=
  let r := lruSelect (·.used) (·.inUse) (fun s t => s + t.size) id budget 0 ts
  (r.1, r.2.1)

/-! ## Why nothing matched (C15a-B1)

A `get` that finds no valid entry says why, so a cache that silently does nothing (a
client from before C29, whose workspace names no `@toolchain`; another platform; other
sources) is visible. Only for the message: `get`'s plan does not use it. -/

/-- The class of an input that did not match: a pseudo-input by name (pins together),
a Lake file, or a source. -/
def missClass (p : String) : String :=
  if p.startsWith "@pin/" then "pins"
  else if p.startsWith "@" then p
  else if p.endsWith ".lean" && p != "lakefile.lean" then "sources"
  else "lake files"

/-- For each class, how many records have an input of that class that the workspace
does not match (a record can count in several classes), in order of first appearance. -/
def missCounts (ws : WS) (idx : Index) : List (String × Nat) :=
  idx.foldl (fun acc (_, e) =>
    let cs := ((e.ins.filter fun (p, h) => ws p != some h).map (missClass ·.1)).eraseDups
    cs.foldl (fun acc c =>
      if acc.any (·.1 == c) then acc.map fun (c', n) => if c' == c then (c', n + 1) else (c', n)
      else acc ++ [(c, 1)]) acc) []

section
private def wsT : WS := fun p => [("@toolchain", "t"), ("@platform", "mac"), ("A.lean", "a"),
  ("lean-toolchain", "v")].lookup p
private def rec_ (ins : List (String × String)) : String × Entry := ("k", ⟨ins, [], []⟩)
#guard missCounts wsT [rec_ [("@toolchain", "t"), ("@platform", "linux"), ("A.lean", "a")],
  rec_ [("@toolchain", "u"), ("@platform", "linux"), ("A.lean", "b")],
  rec_ [("@toolchain", "t"), ("@platform", "mac"), ("A.lean", "a")]] =
  [("@platform", 2), ("@toolchain", 1), ("sources", 1)]
#guard missCounts wsT [rec_ [("@pin/batteries", "r"), ("lean-toolchain", "w"), ("B.lean", "b")]] =
  [("pins", 1), ("lake files", 1), ("sources", 1)]
#guard missCounts wsT [] = []
end

end Mochi.BuildCache
