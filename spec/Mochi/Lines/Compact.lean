import Mochi.Lines.Incremental

/-!
# Tombstone compaction behind a horizon (C11, statements)

A deleted line stays in the graph state `G` as a tombstone: its vertex, its
edges and their kills. Tombstones are what lets a later insert be placed
relative to a line deleted in the meantime (Pijul, RGA). Once every op that
can still arrive has seen a delete of the line (the line is *behind the
horizon*), nothing can name it again, and its tombstone is only a carrier of
reachability between the lines around it.

`G.compact X g` removes the vertices `X` and every edge touching them, and
contracts each path `a → x₁ → … → xₙ → b` (`a`, `b` not in `X`, every `xᵢ` in
`X`) into a *pseudo-edge* `a → b` (Pijul's pseudo-edges). The pseudo-edge
takes the creator and kills of the last hop `xₙ → b`, so the incoming edges of
every remaining line keep their dead flags: aliveness and zombies are
unchanged, and so is reachability among the remaining vertices. Pseudo-edges
with the same ends and the same dead flag are merged (one representative
creator): every creator involved is behind the horizon, so every later delete
saw all of them and treats them alike. Without the merge, `n` deleted
concurrent lines leave `n` parallel pseudo-edges (`tools/compact_check.py`,
stress), so head size would still grow with history.

Statements (`Prop`s, checked by brute force first: `tools/compact_check.py`;
proved in `Lines/Proof/Compact.lean`: `compact_denotes_iff`, `compact_iff_spec`,
`compact_fold_iff`, `compact_still_dead`):

* `CompactDenotesIff`: on a well-formed history, compacting any set of dead
  lines leaves the denotation unchanged; with `graggle_iff_spec`, the
  compacted graph denotes exactly the specification (`compact_iff_spec`).
* `CompactFoldIff`: if `X` is dead in `ops` and behind the horizon of the later
  ops `more` (every op of `more` saw a delete of each line of `X`), applying
  `more` one op at a time to the compacted graph never fails, and the result
  denotes exactly what the specification of `ops ++ more` denotes. This is
  `graggle_iff_spec` restated for a compacted head that keeps evolving.
* `CompactStillDead`: such `X` stays dead in `ops ++ more`.

The horizon condition is needed: with `X` dead but not behind the horizon,
a later op may name a line of `X` and the fold gets stuck
(`compact_check.py` K5; `gate_needed` below is one such history).

**The gate.** mochi keeps a horizon `H`: the ops of the horizon change and its
ancestors. It compacts only lines with a delete in `H`, and accepts a later op
only if its past contains `H` (`gateOK`). `gate_behind` (proved): ops that pass
the gate are behind the horizon of every compacted line, so `CompactFoldIff`
applies to them. A change whose base is older than the horizon fails the gate
and is refused with a rebase error (`Impl/Compact.lean`).
-/

namespace Mochi.Lines

open Incr

/-- `x` is a tombstone: inserted, and every incoming edge is killed. -/
def Dead (ops : List Op) (x : OpId) : Prop :=
  x ∈ inserted ops ∧ ∀ e ∈ incoming ops x, e.dead ops = true

/-- `x` is behind the horizon of the later ops `more`: some delete of `x` in
`ops` is in the past of every op of `more`. -/
def Behind (ops more : List Op) (x : OpId) : Prop :=
  ∃ q ∈ ops, q.raw = .del x ∧ ∀ o ∈ more, q.id ∈ o.past

namespace Incr

/-- An anchor among the lines to remove. -/
def inX (X : List OpId) : Anchor → Bool
  | .atom y => X.contains y
  | _ => false

/-- The vertices of `X` reachable from `x` through vertices of `X` only
(including `x`), by at most `n` rounds. -/
def closeX (g : G) (X : List OpId) : Nat → List Anchor → List Anchor
  | 0, seen => seen
  | n + 1, seen =>
    let nxt := g.edges.filterMap fun e =>
      if seen.contains e.src && inX X e.dst && !seen.contains e.dst then some e.dst else none
    if nxt.isEmpty then seen else closeX g X n (seen ++ nxt.eraseDups)

/-- Every contracted path, as (pseudo-edge, last hop). -/
def pseudoAll (g : G) (X : List OpId) : List (Edge × Edge) :=
  g.edges.flatMap fun e =>
    if !inX X e.src && inX X e.dst then
      (closeX g X (g.edges.length + 1) [e.dst]).flatMap fun x =>
        (g.edges.filter fun h => h.src == x && !inX X h.dst).map fun h =>
          (⟨e.src, h.dst, h.creator⟩, h)
    else []

/-- One pseudo-edge per (source, target, dead flag of the last hop). -/
def mergePseudo (g : G) (ps : List (Edge × Edge)) : List (Edge × Edge) :=
  ps.foldl (fun acc p =>
    if acc.any fun q => q.1.src == p.1.src && q.1.dst == p.1.dst && g.dead q.2 == g.dead p.2 then acc
    else acc ++ [p]) []

/-- Remove the tombstones `X`, contracting paths through them. -/
def G.compact (X : List OpId) (g : G) : G :=
  let keep := g.edges.filter fun e => !inX X e.src && !inX X e.dst
  let ps := mergePseudo g (pseudoAll g X)
  ⟨g.verts.filter (fun x => !X.contains x),
   keep ++ ps.map (·.1),
   g.kills.filter (fun k => keep.contains k.1) ++
     ps.flatMap fun p => (g.kills.filter (·.1 == p.2)).map fun k => (p.1, k.2)⟩

/-- Fold `apply` over later ops from a graph state. -/
def G.applyAll (g : G) (l : List Op) : Option G := l.foldlM (fun g o => apply o g) g

end Incr

/-! ## Statements -/

/-- Compacting dead lines leaves the denotation unchanged. -/
def CompactDenotesIff : Prop :=
  ∀ (ops : List Op) (X : List OpId) (d : Doc), Hist ops → (∀ x ∈ X, Dead ops x) →
    ((G.compact X (canon ops)).Denotes d ↔ (canon ops).Denotes d)

/-- `graggle_iff_spec` for a compacted head. -/
def CompactIffSpec : Prop :=
  ∀ (ops : List Op) (X : List OpId) (d : Doc), Hist ops → (∀ x ∈ X, Dead ops x) →
    ((G.compact X (canon ops)).Denotes d ↔ SpecDenotes ops d)

/-- `graggle_iff_spec` for a compacted head that keeps evolving: later ops
that are all past the horizon apply to the compacted state, and the result
denotes exactly the specification of the whole history. -/
def CompactFoldIff : Prop :=
  ∀ (ops more : List Op) (X : List OpId) (d : Doc), Hist (ops ++ more) →
    (∀ x ∈ X, Dead ops x ∧ Behind ops more x) →
    ∃ g, (G.compact X (canon ops)).applyAll more = some g ∧ (g.Denotes d ↔ SpecDenotes (ops ++ more) d)

/-- Lines behind the horizon stay dead. -/
def CompactStillDead : Prop :=
  ∀ (ops more : List Op) (X : List OpId), Hist (ops ++ more) →
    (∀ x ∈ X, Dead ops x ∧ Behind ops more x) → ∀ x ∈ X, Dead (ops ++ more) x

/-! ## The gate -/

/-- A later op passes the horizon gate: it saw every op of the horizon. -/
def gateOK (H : List OpId) (o : Op) : Bool := H.all fun i => o.past.contains i

/-- Ops that pass the gate are behind the horizon of every line compacted
with a delete in the horizon. -/
theorem gate_behind {ops more : List Op} {X H : List OpId}
    (hX : ∀ x ∈ X, ∃ q ∈ ops, q.raw = .del x ∧ q.id ∈ H)
    (hg : ∀ o ∈ more, gateOK H o = true) : ∀ x ∈ X, Behind ops more x := by
  intro x hx
  obtain ⟨q, hq, hr, hH⟩ := hX x hx
  refine ⟨q, hq, hr, fun o ho => ?_⟩
  have h := hg o ho
  simp only [gateOK, List.all_eq_true, List.contains_iff_mem] at h
  exact h q.id hH

/-- The gate is needed: line 0 is inserted and deleted (horizon `[0, 1]`); an
op concurrent with the delete inserts after line 0. It fails the gate; on the
uncompacted head it applies, on the compacted head it is stuck. -/
theorem gate_needed :
    let ops : List Op := [⟨0, .ins .start .stop, []⟩, ⟨1, .del 0, [0]⟩]
    let o : Op := ⟨2, .ins (.atom 0) .stop, [0]⟩
    gateOK [0, 1] o = false ∧ (canon ops).applyAll [o] ≠ none ∧
      (G.compact [0] (canon ops)).applyAll [o] = none := by
  decide

end Mochi.Lines
