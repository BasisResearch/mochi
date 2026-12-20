import Mochi.Decl.Stored
import Mochi.Decl.Order
import Mochi.Impl.Workspace

/-!
# The per-declaration redesign: statements (stage 1)

`docs/decl-redesign.md`, board item `K-decl-read-write-sets`. **Statements
only.** Every theorem below is a `def NAME : Prop`, a proposition to be proved
later; nothing here is proved, nothing here changes an existing statement, and
nothing on the landing path moves.

What this redesigns. C25 already gives staleness per declaration (`StaleD`)
with tight edges (`Decl/Edge.lean`), reads stored as `@decl` read paths
(`Decl/Stored.lean`) and same-place inserts ordered by landing
(`Decl/Order.lean`) — all keyed on a declaration's **line span**. Three things
that does not give:

1. **Early cutoff.** A proof-only change rewrites lines inside a theorem's
   span, so every reader of that theorem is flagged, although no dependent's
   elaboration can observe a proof term.
2. **Identity that survives the diff planner.** A span is a list of line ids,
   and `DiffPlans.provenance` shows two equally long valid alignments that
   delete *different* line ids. Here a declaration is named by `DKey` — file,
   qualified name, ordinal — which is a function of the text.
3. **A read set smaller than the import closure.** Median 415 paths, max 2,358
   on Mochi's own store.

The statements, in the order of the brief:

* (a) `FibrewiseAgrees` — conservativity: where the per-declaration merge
  commits to a result, it is the document today's line merge gives.
* (b) `DisjointDeclsClean`, `DisjointLandingsFlagFree` — changes to different
  declarations of one file do not conflict and do not flag one another.
* (c) `IStale_le` (no new false alarms), `IfaceStableAlongChain` (S1 at
  interface granularity: early cutoff telescopes), `IElabSerializable` (the
  same at elaboration level, **under the trust point** `IfaceComplete`).
* (d) `ProofBlind`, `ProofOnlyNoWrite`, `ProofOnlyNotStale` — a proof-only
  change to a theorem does not change its interface and flags nobody.
* (e) `PlanCostBounded`, `PlanCostIgnoresImports` — planning cost is the change
  plus the touched declarations' dependents, not the import closure.
* (f) `NoOpLaw`, `Canonical`/`CanonicalUnique`, `UnitStable`/`NoChurn`,
  `WritesPlanFree` — the no-op law, a canonical tie-break that makes line
  identity deterministic, and plan-independence of the declaration layer.

The trust point is `IfaceComplete` and only `IfaceComplete`: it says a
declaration's elaboration is a function of the interfaces its change read.
That is **false for Lean in general** — `simp` sets, instances, notation,
`macro_rules` and `decide` can depend on more — so it appears only ever as a
hypothesis, never as a conclusion. The consequence, spelled out in
`docs/decl-redesign.md` §10: stale flags become advisory and precise, and the
guarantee has to be the green head (`K-green-head`).
-/

namespace Mochi.Decl.Statements

open Mochi Mochi.Lines

/-! ## 1. Declaration units -/

/-- A line's text. -/
abbrev Text := List UInt8

/-- A file as the diff planner and the parser see it: its lines, each with its
line id, in file order. The same shape `Impl.diffLines` takes. -/
abbrev FileText := List (Lines.OpId × Text)

/-- **A declaration unit's key**: the file, the fully qualified name, and an
ordinal among units of that file with the same name.

The ordinal is 0 in every legal Lean file; it exists only so that the key is
total on a mid-edit file with a duplicated name. Crucially the key mentions no
line id, so it is a function of the file's *text* and not of the alignment the
diff planner chose — see `WritesPlanFree`. -/
structure DKey where
  file : Path
  name : List String
  ord : Nat
  deriving DecidableEq, Repr

/-- **The interface of a declaration unit**: everything about it that a
dependent's elaboration can observe.

The body is present only for an unfoldable keyword. For a `theorem`, `lemma`
or `axiom` the body is the proof term, which no dependent can observe because
`Prop` is proof-irrelevant; dropping it is the early cutoff of "Build systems
à la carte". The scope and the attributes are in, because the same text
elaborates differently under a different `open` and because `@[simp]` changes
how *other* declarations elaborate. -/
structure IfaceVal where
  kw : String
  name : List String
  /-- The namespace components and the `open`s in force where it is declared
  (`Search.Decl.ns`, `Search.Decl.opens`). -/
  scope : List (List String)
  /-- Attribute words, as written (`@[simp]`, `@[instance]`, …). -/
  attrs : List String
  /-- The signature: up to and including the `:=` or `by`. -/
  sig : List Text
  /-- The body, **only** when the keyword is unfoldable. -/
  body : List Text
  deriving DecidableEq, Repr

/-- The interface a change observed at a key. `none` means "the declaration
was absent", which is a real observation: a declaration appearing can shadow a
name. -/
abbrev Iface := Option IfaceVal

/-- The keywords whose body is a proof term, so that a dependent cannot
observe it. -/
def proofKinds : List String := ["theorem", "lemma", "axiom"]

/-- Whether a dependent may unfold this unit's body. -/
def unfoldable (kw : String) : Bool := !proofKinds.contains kw

/-- **One declaration unit of a Lean file**, as the extractor sees it: one
named declaration with its doc comment and attribute lines
(`Search.fileDecls` already computes this partition).

Everything in a `.lean` file that is *not* a declaration — `import`,
`namespace`/`section`/`end`, `open`, `variable`, `set_option`, `attribute`,
`macro`, `notation`, `example`, anonymous `instance`, `mutual`, comments
between declarations — is a *context unit*, kept line-level and conflicting as
today (`Layer.ctx`). That is deliberate: those are exactly the commands that
change how later code elaborates without naming it, the same line
`Decl/Order.lean` draws with `plainBlock`. -/
structure DUnit where
  key : DKey
  kw : String
  scope : List (List String)
  attrs : List String
  sig : List Text
  body : List Text
  /-- The line ids of the whole unit, in file order. -/
  ids : List Lines.OpId
  /-- The index of its first line in the file. -/
  start : Nat
  deriving DecidableEq, Repr

/-- The interface of a unit. -/
def ifaceOf (u : DUnit) : IfaceVal :=
  ⟨u.kw, u.key.name, u.scope, u.attrs, u.sig, if unfoldable u.kw then u.body else []⟩

/-- Two units are the same declaration with the same text; their line ids and
their position may differ. -/
def sameText (u v : DUnit) : Prop :=
  u.key = v.key ∧ u.kw = v.kw ∧ u.scope = v.scope ∧ u.attrs = v.attrs ∧
    u.sig = v.sig ∧ u.body = v.body

/-- **The declaration layer of one file**: its units in file order, and the
line ids that are in no unit (the context units). -/
structure Layer where
  units : List DUnit
  ctx : List Lines.OpId
  deriving DecidableEq, Repr

/-- The unit of a key, if the file has one. -/
def Layer.find (L : Layer) (d : DKey) : Option DUnit :=
  L.units.find? fun u => decide (u.key = d)

/-- The interface at a key: `none` when the declaration is absent. -/
def Layer.ifaceAt (L : Layer) (d : DKey) : Iface := (L.find d).map ifaceOf

/-- **An extractor** turns a file's numbered text into its layer. It is derived
data (G7), so anyone can recompute and check it: `Search.fileDecls` (C9's line
classifier) is the intended first instance, C17's in-process elaborator the
later one. It is a parameter of every statement below, so that swapping one for
the other does not change a single proposition. -/
structure Extractor where
  layer : Path → FileText → Layer

/-- The layer's units are slices of the file: `u.ids` is the run of line ids
starting at `u.start`. A well-formedness condition the parser satisfies. -/
def LayerOK (E : Extractor) (p : Path) (t : FileText) : Prop :=
  ∀ u ∈ (E.layer p t).units, u.ids = ((t.drop u.start).take u.ids.length).map (·.1)

/-! ## 2. Reads, writes, staleness -/

/-- **A declaration read**: a key, and the interface the change saw there.
Compare `Decl.DRead`, which names a line span instead. -/
structure IRead where
  key : DKey
  iface : Iface
  deriving DecidableEq, Repr

/-- **The interface pairs a step writes**: for every key whose interface
changed, the old pair and the new one; for a key whose interface is unchanged,
**nothing at all**.

Writing nothing for an unchanged interface is the early cutoff. Writing *both*
sides is what makes the flag symmetric: a reader of the old interface and a
reader of the new one are both flagged, so two changes that independently
produce the same interface still flag each other, as they do today. -/
def ifaceWrites (before after : Layer) : List IRead :=
  (before.units.map (·.key) ++ after.units.map (·.key)).eraseDups.flatMap fun d =>
    let b := before.ifaceAt d
    let a := after.ifaceAt d
    if b = a then [] else [⟨d, b⟩, ⟨d, a⟩]

/-- The interface pairs stored with a landing. In the engine these are stored
as read paths and decoded to footprint keys, exactly as `Decl.drEnc` and
`Decl.readKeys` do for spans, so `Generic.landFlags` stays path-level; here it
is a parameter. -/
abbrev IWrites := Change Impl.R → IRead → Prop

/-- The text of each path under a set of changes. `Impl.Workspace` computes it;
here it is a parameter. -/
abbrev Content := List (Change Impl.R) → Path → FileText

/-- The content depends only on *which* changes there are, never on their
order: `view_congr` for text. -/
def ContentOK (T : Content) : Prop :=
  ∀ S₁ S₂ p, (∀ c, c ∈ S₁ ↔ c ∈ S₂) → T S₁ p = T S₂ p

/-- **The engine's obligation on `IWrites`**: the pairs stored with a change
are the interfaces its own step changed, measured against its causal past. -/
def IWritesOK (E : Extractor) (T : Content) (S : List (Change Impl.R)) (w : IWrites) : Prop :=
  ∀ c' ∈ S, ∀ base : List (Change Impl.R),
    (∀ e, e ∈ base ↔ e ∈ S ∧ InPast S c'.id e.id) →
    ∀ x, w c' x ↔ ∃ p ∈ c'.writes,
      x ∈ ifaceWrites (E.layer p (T base p)) (E.layer p (T (base ++ [c']) p))

/-- **Interface staleness, witness by witness.** `c'` landed, `c` did not see
it, and it either wrote an interface pair `c` read or wrote a path `c` read
that the declaration layer does not cover (`L` is the set of Lean paths whose
reads were recorded per declaration). The shape is `Decl.StaleD`'s, with the
span disjunct replaced by an interface disjunct. -/
def IStaleBy (r : Repo Impl.R) (c : Change Impl.R) (L : List Path) (D : List IRead)
    (w : IWrites) (c' : Change Impl.R) : Prop :=
  c' ∈ r.landed ∧ ¬ InPast r.store c.id c'.id ∧ c'.id ≠ c.id ∧
    ((∃ p ∈ c.reads, p ∉ L ∧ p ∈ c'.writes) ∨ ∃ x ∈ D, w c' x)

/-- **The stale flag at interface granularity.** -/
def IStale (r : Repo Impl.R) (c : Change Impl.R) (L : List Path) (D : List IRead)
    (w : IWrites) : Prop :=
  ∃ c', IStaleBy r c L D w c'

/-! ## 3. (a) Conservativity: the per-declaration merge is today's line merge -/

/-- The lines of unit `u` an operation touches, with P1's edge rule
(`Decl.edgeAtoms`): an insert whose down anchor is `u`'s first line, or whose
up anchor is its last, lands *outside* `u`. -/
def touches (u : DUnit) (o : Lines.Op) : Bool :=
  match u.ids.head?, u.ids.getLast? with
  | some a, some b => (edgeAtoms a b o).any fun y => u.ids.contains y
  | _, _ => false

/-- The operations of `H` that fall inside unit `u`: its fibre. -/
def opsIn (u : DUnit) (H : List Lines.Op) : List Lines.Op := H.filter (touches u)

/-- The layer is well formed as a partition: distinct keys, and units whose
line sets do not overlap.

Without this `Partitioned` accepts `L.units = [u, u]` — its uniqueness clause is
`u = v`, which two copies satisfy — and `FibrewiseAgrees` then concludes
`[1] = [1,1]`. Checked against the 2026-12-20 review (finding 8). -/
def LayerDistinct (L : Layer) : Prop :=
  (L.units.map (·.key)).Nodup ∧
    ∀ u ∈ L.units, ∀ v ∈ L.units, u.key ≠ v.key → ∀ y ∈ u.ids, y ∉ v.ids

/-- The clean-base hypothesis of the fibred merge: every operation falls inside
exactly one unit, and none falls in a context unit. When this fails — a
context edit, a parse failure, an order conflict between two new declarations —
the file falls back to lines, as it does today. Pair it with `LayerDistinct`:
on its own this accepts a layer listing the same unit twice. -/
def Partitioned (L : Layer) (H : List Lines.Op) : Prop :=
  ∀ o ∈ H, (∃ u, u ∈ L.units ∧ touches u o = true) ∧
    ∀ u v, u ∈ L.units → v ∈ L.units → touches u o = true → touches v o = true → u = v

/-- **(a) Conservativity.** When the operations of a Lean file partition by
declaration, the file's document is the concatenation, in unit order, of the
per-unit documents. So where the per-declaration merge commits to a result, it
is exactly the document today's line merge gives — `graggle_iff_spec` is
applied in each fibre and nothing about it is weakened.

Why it matters: this is the statement that says the redesign is not a new
merge algorithm competing with the proved one. It is "colimits in a fibration
are computed componentwise", and it is the precise sense in which two changes
to disjoint declarations reduce to Mochi's proved line merge. -/
def FibrewiseAgrees : Prop :=
  ∀ (L : Layer) (H : List Lines.Op) (ds : DKey → Lines.Doc) (d : Lines.Doc),
    Lines.Hist H → LayerDistinct L → Partitioned L H →
    (∀ u ∈ L.units, Lines.SpecDenotes (opsIn u H) (ds u.key)) →
    Lines.SpecDenotes H d →
    d = L.units.flatMap fun u => ds u.key

/-! ## 4. (b) Different declarations do not conflict -/

/-- **(b) Changes to different declarations of one file commute.** If `A` lands
inside unit `uA` and `B` inside a different unit `uB`, the merged file is
clean — some document satisfies the spec, so there is no zombie and every
serial explanation agrees — and the same document arises in either landing
order.

Why it matters: this is the board item's done-when. Kensa's L367 and L374 are
three file conflicts today (`Isa.lean`, `BufSeg.lean`, `Prod.lean`); whether
this statement removes them depends on those conflicts being between different
declarations, which the replay in `docs/decl-redesign.md` §12 has to show. -/
def DisjointDeclsClean : Prop :=
  ∀ (L : Layer) (H A B : List Lines.Op) (uA uB : DUnit) (d : Lines.Doc),
    Lines.Hist (H ++ A ++ B) → Lines.Hist (H ++ B ++ A) →
    Lines.SpecDenotes H d → LayerDistinct L → Partitioned L H →
    -- each branch must itself be clean: two concurrent inserts between the same
    -- two lines are an order conflict *within* a branch, and no statement about
    -- declaration disjointness can resolve that (2026-12-20 review, finding 8)
    (∃ dA, Lines.SpecDenotes (H ++ A) dA) → (∃ dB, Lines.SpecDenotes (H ++ B) dB) →
    uA ∈ L.units → uB ∈ L.units → uA.key ≠ uB.key →
    (∀ o ∈ A, touches uA o = true ∧ ∀ u ∈ L.units, touches u o = true → u.key = uA.key) →
    (∀ o ∈ B, touches uB o = true ∧ ∀ u ∈ L.units, touches u o = true → u.key = uB.key) →
    ∃ d', Lines.SpecDenotes (H ++ A ++ B) d' ∧ Lines.SpecDenotes (H ++ B ++ A) d'

/-- **(b′) The same at the repository level.** A landing whose Lean reads are
all recorded per declaration, and none of whose interface pairs the other
landing wrote, is not stale because of it. This is the "no" side of
`predictConflict` (`architecture.md` Level C) at declaration granularity.

Why it matters: it is what an agent sees. Two agents proving two lemmas of one
file both land clean. -/
def DisjointLandingsFlagFree : Prop :=
  ∀ (r : Repo Impl.R) (c c' : Change Impl.R) (L : List Path) (D : List IRead) (w : IWrites),
    (∀ p ∈ c.reads, p ∈ L) → (∀ x ∈ D, ¬ w c' x) →
    ¬ IStaleBy r c L D w c'

/-! ## 5. (c) Staleness soundness -/

/-- **(c0) The interface flag never fires where today's path flag would not.**
The analogue of the proved `Decl.staleD_le`, under the same side conditions:
every declaration read is at a path the change read, and interface pairs are
written only at paths the landing writes.

Why it matters: it is the guarantee that the redesign can only *remove* stale
flags, so no agent is worse off than today. -/
def IStale_le : Prop :=
  ∀ (r : Repo Impl.R) (c : Change Impl.R) (L : List Path) (D : List IRead) (w : IWrites),
    (∀ x ∈ D, x.key.file ∈ c.reads) →
    (∀ (c' : Change Impl.R) (x : IRead), w c' x → x.key.file ∈ c'.writes) →
    IStale r c L D w → Stale r c

/-- **(c1) S1 at interface granularity: early cutoff telescopes.** Along the
chain of file states from a change's causal past to main, if no single step
wrote an interface pair at key `d`, then `d` has on main exactly the interface
it had in the past.

Why it matters: this is the one place where early cutoff could be unsound. The
flag is computed per landing, one step at a time; the guarantee the agent needs
is about the two ends of the chain. Without this statement, "no step changed
it" and "it is unchanged" are different claims. -/
def IfaceStableAlongChain (E : Extractor) : Prop :=
  ∀ (T : Content) (chain : List (List (Change Impl.R))) (d : DKey) (p : Path) (a b : _),
    d.file = p →
    (∀ i x y, chain[i]? = some x → chain[i+1]? = some y →
      ∀ z ∈ ifaceWrites (E.layer p (T x p)) (E.layer p (T y p)), z.key ≠ d) →
    chain.head? = some a → chain.getLast? = some b →
    (E.layer p (T a p)).ifaceAt d = (E.layer p (T b p)).ifaceAt d

/-- **An elaboration model**: what each declaration elaborates to, given the
text of every path. Abstract, because Mochi cannot define Lean's elaborator. -/
structure ElabModel where
  Result : Type
  run : (Path → FileText) → DKey → Result

/-- **THE TRUST POINT.** `IfaceComplete E M D d`: the elaboration of `d` is a
function of the interfaces in `D`. Any two file states that agree with `D` on
every pair elaborate `d` the same way.

This is **false for Lean in general**: adding a `@[simp]` lemma, an `instance`,
a `notation`, a `macro_rules` case or an `attribute` changes how a proof
elaborates without appearing in anybody's read set, and tactics can depend on
reducibility settings, elaboration order and auto-bound implicits. So it occurs
only as a hypothesis, never as a conclusion, and `docs/decl-redesign.md` §10
draws the consequence: stale flags become advisory and precise, and the
guarantee is the green head, whose invariant must not depend on read sets
being complete. -/
def IfaceComplete (E : Extractor) (M : ElabModel) (D : List IRead) (d : DKey) : Prop :=
  ∀ f g : Path → FileText,
    (∀ x ∈ D, (E.layer x.key.file (f x.key.file)).ifaceAt x.key = x.iface) →
    (∀ x ∈ D, (E.layer x.key.file (g x.key.file)).ifaceAt x.key = x.iface) →
    M.run f d = M.run g d

/-- **(c2) Elaboration-level S1, under the trust point.** If a change is not
interface-stale — so, by (c1), every pair it read still holds on main — and
the trust point holds for what it read, then every declaration it wrote
elaborates on main exactly as it did in the change's own causal past. This is
`serializable`'s meaning ("`c` ran on the state it observed") lifted from file
content to elaboration.

Why it matters: it is the *whole* claim of the redesign, and it says exactly
where the claim is bought on credit. The first hypothesis is the trust point;
every other hypothesis is discharged by (c1). -/
def IElabSerializable (E : Extractor) : Prop :=
  ∀ (M : ElabModel) (T : Content) (past main : List (Change Impl.R)) (D : List IRead) (d : DKey),
    IfaceComplete E M D d →
    (∀ x ∈ D, (E.layer x.key.file (T past x.key.file)).ifaceAt x.key = x.iface) →
    (∀ x ∈ D, (E.layer x.key.file (T main x.key.file)).ifaceAt x.key = x.iface) →
    M.run (T past) d = M.run (T main) d

/-! ## 6. (d) A proof-only change flags nobody -/

/-- **(d1) A theorem's interface does not depend on its proof.** Immediate from
`ifaceOf`, and stated anyway because it is the definitional fact the whole
early cutoff rests on: `Prop` is proof-irrelevant, so no dependent's
elaboration can observe the proof term. -/
def ProofBlind : Prop :=
  ∀ (u : DUnit) (b : List Text), u.kw ∈ proofKinds → ifaceOf { u with body := b } = ifaceOf u

/-- A proof-only edit of one file: the same units in the same order, with the
same key, keyword, scope, attributes and signature, differing only in the body
of theorem-like units. -/
def ProofOnly (before after : Layer) : Prop :=
  before.ctx = after.ctx ∧ before.units.length = after.units.length ∧
    ∀ (i : Nat) (u v : DUnit), before.units[i]? = some u → after.units[i]? = some v →
      v.key = u.key ∧ v.kw = u.kw ∧ v.scope = u.scope ∧ v.attrs = u.attrs ∧ v.sig = u.sig ∧
        (v.body = u.body ∨ u.kw ∈ proofKinds)

/-- **(d2) A proof-only change writes no interface pair.** -/
def ProofOnlyNoWrite : Prop :=
  ∀ before after, ProofOnly before after → ifaceWrites before after = []

/-- **(d3) …so it makes no dependent stale.** The reader's Lean reads must all
be recorded per declaration (`∀ p ∈ c.reads, p ∈ L`); otherwise the path-level
disjunct still fires, which is exactly today's behaviour.

Why it matters: in a proof repository most landings are proof edits, so this
is where the false-alarm rate actually falls. On Mochi's own store 231 of the
661 landings carrying a read set are stale. -/
def ProofOnlyNotStale (E : Extractor) : Prop :=
  ∀ (T : Content) (S : List (Change Impl.R)) (w : IWrites) (r : Repo Impl.R)
    (c c' : Change Impl.R) (base : List (Change Impl.R)) (L : List Path) (D : List IRead),
    IWritesOK E T S w → c' ∈ S →
    (∀ e, e ∈ base ↔ e ∈ S ∧ InPast S c'.id e.id) →
    (∀ p ∈ c.reads, p ∈ L) →
    (∀ p ∈ c'.writes, ProofOnly (E.layer p (T base p)) (E.layer p (T (base ++ [c']) p))) →
    ¬ IStaleBy r c L D w c'

/-! ## 7. (e) The cost bound this enables -/

/-- Which declarations use which: the dependency graph the planner walks. -/
structure DepGraph where
  dependents : DKey → List DKey

/-- What a landing presents to the planner. -/
structure PlanInput where
  /-- Lines the change adds or deletes. -/
  delta : Nat
  /-- The declarations whose interface it changed. -/
  wrote : List DKey
  /-- The paths it imported — today's read set, the import closure. -/
  imported : List Path
  /-- The declarations it elaborated against. -/
  ireads : List IRead

/-- The keys a planner has to inspect: the declarations the change wrote, and
their dependents. -/
def planKeys (G : DepGraph) (c : PlanInput) : List DKey :=
  (c.wrote ++ c.wrote.flatMap G.dependents).eraseDups

/-- **(e) Planning cost is bounded by the size of the change plus the touched
declarations' dependents.**

Why it matters: `land_cost` (`Impl/LandingIndexed.lean:1257`) today bounds a
landing by `9·(1 + |deps| + |reads| + |writes| + absorbSize)`, and `|reads|` is
the import closure — median 415 paths and max 2,358 on Mochi's own store. This
replaces that term with the dependents of what actually changed.

**This is a placeholder interface, not yet a contract on an implementation.**
`cost` is an arbitrary function, so the constant-zero function satisfies this and
`PlanCostIgnoresImports` for every `k` (2026-12-20 review, finding 10). What it
still owes: which work is charged — extraction, read recording, key matching,
index maintenance, flag lookup — and a reverse-index correctness invariant. The
`1 +` is there because planning a change that touches nothing is not free, which
the earlier bound forced it to be.

Reusing C17 does **not** by itself supply this bound: `Facts.Fp.changedSet`
scans both environments and `grow` and `closed` scan the environment, so an
incremental implementation needs its own bound and its own refinement proof. -/
def PlanCostBounded (k : Nat) (cost : DepGraph → PlanInput → Nat) : Prop :=
  ∀ G c, cost G c ≤ k * (1 + c.delta + (planKeys G c).length)

/-- **(e′) …and the bound does not grow with the import closure.** Adding an
import whose declarations the change did not elaborate against leaves the
planning cost unchanged.

Why it matters: this is the half of (e) that can fail, and the half that is
false today — opening one more file adds every path in its closure to the read
set. Without (e′), (e) is satisfied by any cost function that quietly keeps
charging for imports. -/
def PlanCostIgnoresImports (cost : DepGraph → PlanInput → Nat) : Prop :=
  ∀ G c p, (∀ x ∈ c.ireads, x.key.file ≠ p) →
    cost G { c with imported := p :: c.imported } = cost G c

/-! ## 8. (f) The planner: the no-op law and a canonical tie-break -/

/-- A proposed alignment: matched index pairs, as `Impl.lcsPairs` returns. -/
abbrev Plan := List (Nat × Nat)

/-- A diff planner. Untrusted: its output is validated by `Impl.validPairs`
before use. -/
abbrev Planner := List Text → List Text → Plan

/-- Emission from a proposed plan, validated first — exactly the body of
`Impl.diffLines` with `lcsPairs` replaced by a parameter. -/
def emitWith (P : Planner) (base : List Nat) (old : FileText) (new : List Text) (next : Nat) :
    List Lines.Op × List (Nat × Text) × Nat :=
  let a := old.map (·.2)
  let p := P a new
  let pairs := if Impl.validPairs a new p then p else []
  let ids := old.map (·.1)
  let km := Impl.keepMap pairs ids new.length
  let kept := pairs.filterMap fun (i, _) => ids[i]?
  let (dels, past, n) := Impl.delOps kept ids base next
  let (ins, texts, n) := Impl.insOps km 0 new [] past n
  (dels ++ ins, texts, n)

/-- `emitWith Impl.lcsPairs` is Mochi's own `Impl.diffLines`
(`DiffPlans.original`), so every statement in this section is about today's
emitter and not a new one. -/
def EmitIsDiffLines : Prop :=
  ∀ (base : List Nat) (old : FileText) (new : List Text) (next : Nat),
    emitWith Impl.lcsPairs base old new next = Impl.diffLines base old new next

/-- **(f1) The no-op law**: an unchanged file emits no operation, consumes no
line id and leaves the next id where it was.

Why it matters: `DiffPlans.churn` shows a *validated* empty plan that emits two
operations on an unchanged one-line file, so this does not come for free; it is
`keepUnchanged`/`guarded` as a condition on the planner. -/
def NoOpLaw (P : Planner) : Prop :=
  ∀ (base : List Nat) (old : FileText) (next : Nat),
    emitWith P base old (old.map (·.2)) next = ([], [], next)

/-- Lexicographic order on both components of a plan's pairs.

Comparing only the base indices does **not** determine the alignment: for old
`[A]` and new `[A,A]` the two longest valid plans `[(0,0)]` and `[(0,1)]` have
the same base indices, so each is below the other and two canonical planners may
differ. Proved against the 2026-12-20 review (`leLexFst_cannot_separate`), which
is why the target index is now part of the order. -/
def leLex : Plan → Plan → Prop
  | [], _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys =>
      x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2 < y.2 ∨ (x.2 = y.2 ∧ leLex xs ys)))

/-- **(f2) The canonical tie-break**: valid, longest, and among the longest the
least in base indices.

Why it matters: `DiffPlans.provenance` exhibits two equally long valid
alignments of `[A₇,A₈] → [A]` that delete *different* line ids (8 and 7), so
"longest" alone does not determine line identity. This picks one — on that
example `[(0,0)]`, which keeps line 7 — and the choice is now *specified*
rather than inherited from a heuristic. -/
def Canonical (P : Planner) : Prop :=
  (∀ a b, Impl.validPairs a b (P a b) = true) ∧
  (∀ a b q, Impl.validPairs a b q = true → q.length ≤ (P a b).length) ∧
  (∀ a b q, Impl.validPairs a b q = true → q.length = (P a b).length → leLex (P a b) q)

/-- **(f2′) Determinism.** Any two canonical planners agree, so the emitted
operations, line identity, blame and per-line provenance are functions of
(base text, new text) alone, and anyone can reproduce them (G7).

Why it matters: it is the half of (f2) that makes the condition worth
imposing. A tie-break nobody can reproduce is no better than a heuristic. -/
def CanonicalUnique : Prop :=
  ∀ P Q, Canonical P → Canonical Q → ∀ a b, P a b = Q a b

/-- **(f2″) …and a canonical planner exists.** Uniqueness is empty if nothing
satisfies the condition, so the order must also be shown to have a least element
among the longest valid alignments. Asked for by the 2026-12-20 review together
with the tie-break fix. -/
def CanonicalExists : Prop := ∃ P, Canonical P

/-- **The planner obligation the declaration layer needs**: for each unit, a
*designated* occurrence in the new text, which the plan matches line by line.

Stated with a chosen occurrence, not with every occurrence. Quantifying over
every offset where a unit's text happens to appear is **unsatisfiable for any
valid planner**: for a one-line unit `[A]` and new text `[A,A]` it demands both
`(0,0)` and `(0,1)`, and `Impl.validPairs` requires strictly increasing indices
on both sides, so it rejects that plan (checked: `validPairs [[65]]
[[65],[65]] [(0,0),(0,1)] = false`). That was the 2026-12-20 review's finding 6,
and the earlier version of this statement was vacuous for the planners it was
meant to constrain.

It is also stated as a condition and not derived, because it does not follow
from "longest, then least": with duplicate lines a longest alignment may match a
unit's line against an equal line elsewhere. The intended planner anchors on
unit boundaries first, as `Impl.lcsPairs` already anchors on the common prefix
and suffix before calling Myers. -/
def UnitStable (E : Extractor) (P : Planner) : Prop :=
  ∀ (p : Path) (old : FileText) (new : List Text),
    ∃ at? : DKey → Option Nat, ∀ u ∈ (E.layer p old).units,
      -- if the unit's text survives anywhere, an occurrence is designated
      ((∃ i, ∀ j, j < u.ids.length → (old.map (·.2))[u.start + j]? = new[i + j]?) →
        (at? u.key).isSome) ∧
      -- and at the designated occurrence the plan matches it line by line
      (∀ i, at? u.key = some i →
        (∀ j, j < u.ids.length → (old.map (·.2))[u.start + j]? = new[i + j]?) ∧
        (∀ j, j < u.ids.length → (u.start + j, i + j) ∈ P (old.map (·.2)) new))

/-- **(f3) Stable units are not churned.** Under a **valid** unit-stable
planner, no emitted operation touches a unit whose text is unchanged — so its
line ids survive, its interface is not written, and no reader of it is flagged.

The validity premise is not decoration. Without it a planner can satisfy
`UnitStable` and still include an invalid pair, in which case `emitWith`
discards the whole plan and emits a full replacement — so the matching
obligation would not justify the conclusion at all (2026-12-20 review,
finding 6). -/
def NoChurn (E : Extractor) : Prop :=
  ∀ (P : Planner) (p : Path) (base : List Nat) (old : FileText) (new : List Text)
    (next : Nat) (u : DUnit) (i : Nat),
    UnitStable E P → (∀ a b, Impl.validPairs a b (P a b) = true) →
    LayerOK E p old → u ∈ (E.layer p old).units →
    (∀ j, j < u.ids.length → (old.map (·.2))[u.start + j]? = new[i + j]?) →
    ∀ o ∈ (emitWith P base old new next).1, touches u o = false

/-- **(f4) The declaration write set does not depend on the plan.** Two
unit-stable planners, however differently they align the lines, touch the same
set of declaration units.

Why it matters: this is the answer to `DiffPlans.provenance` at the level that
matters. Line identities differ between equally long alignments; declaration
keys, which come from the text, do not. So Mochi's per-declaration staleness
stops being a function of `lcsPairs`. -/
def WritesPlanFree (E : Extractor) : Prop :=
  ∀ (P Q : Planner) (p : Path) (base : List Nat) (old : FileText) (new : List Text) (next : Nat),
    UnitStable E P → UnitStable E Q → LayerOK E p old →
    ((E.layer p old).units.filter fun u =>
        (emitWith P base old new next).1.any (touches u)) =
      ((E.layer p old).units.filter fun u =>
        (emitWith Q base old new next).1.any (touches u))

/-! ## 9. Sanity checks on the definitions

These are not the statements; they check that `ifaceWrites` computes the early
cutoff the way the prose says, in the style of `DiffPlans`' `decide` facts. -/

/-- A one-theorem file. -/
private def thm : DUnit :=
  ⟨⟨["A.lean"], ["A", "t"], 0⟩, "theorem", [["A"]], [], [[116]], [[112]], [1, 2], 0⟩

/-- The same declaration as a `def`. -/
private def dfn : DUnit := { thm with kw := "def", key := ⟨["A.lean"], ["A", "f"], 0⟩ }

-- A proof-only edit writes nothing: the early cutoff.
#guard ifaceWrites ⟨[thm], []⟩ ⟨[{ thm with body := [[113]], ids := [1, 3] }], []⟩ == []

-- The same edit to a `def` writes both pairs: its body is unfoldable.
#guard (ifaceWrites ⟨[dfn], []⟩ ⟨[{ dfn with body := [[113]] }], []⟩).length == 2

-- Adding `@[simp]` to a theorem writes both pairs: attributes are in.
#guard (ifaceWrites ⟨[thm], []⟩ ⟨[{ thm with attrs := ["@[simp]"] }], []⟩).length == 2

-- Changing the statement writes both pairs.
#guard (ifaceWrites ⟨[thm], []⟩ ⟨[{ thm with sig := [[117]] }], []⟩).length == 2

-- Moving a declaration (new line ids, new position) writes nothing.
#guard ifaceWrites ⟨[thm], []⟩ ⟨[{ thm with ids := [9, 10], start := 40 }], []⟩ == []

-- Adding a declaration writes the absent pair and the present one.
#guard (ifaceWrites ⟨[thm], []⟩ ⟨[thm, dfn], []⟩).length == 2

/-! ## 10. Axioms

Every statement above is a `def _ : Prop` with no proof, so nothing here can
depend on an axiom. Printed for the record, as the project's rule asks: no
`sorry`, no `axiom`, no `native_decide`. -/

#print axioms FibrewiseAgrees
#print axioms DisjointDeclsClean
#print axioms DisjointLandingsFlagFree
#print axioms IStale_le
#print axioms IfaceStableAlongChain
#print axioms IfaceComplete
#print axioms IElabSerializable
#print axioms ProofBlind
#print axioms ProofOnlyNoWrite
#print axioms ProofOnlyNotStale
#print axioms PlanCostBounded
#print axioms PlanCostIgnoresImports
#print axioms EmitIsDiffLines
#print axioms NoOpLaw
#print axioms Canonical
#print axioms CanonicalUnique
#print axioms UnitStable
#print axioms NoChurn
#print axioms WritesPlanFree
#print axioms IWritesOK
#print axioms ContentOK
#print axioms LayerOK

end Mochi.Decl.Statements
