import Mochi.Decl.Statements

/-!
# D3: exact reads from Lean's own internals (statements)

`docs/decl-redesign.md` §16, board item `K-decl-D3`, decided by Kiran on
2026-12-19. **Statements only**, each a `def NAME : Prop`; nothing is proved.

**Revised 2026-12-20 after a specification review** (Codex gpt-6-astra, high;
`~/.cache/mochi-lead-briefs/DECL-SPEC-REVIEW-codex.md`, response in
`DECL-review-response.md`). Seven of its findings were against this file and all
seven are accepted. The two that changed the shape of the design:

* **Exported interfaces are not the checked declaration's own reads.**
  `Facts.Fp.nodeOf` builds a *theorem*'s node from its **type** alone. That is
  right for what a *reader* of the theorem needs and wrong as the input reads of
  checking the theorem itself: with `axiom h : True` and `theorem p : True := h`,
  `p`'s node never mentions `h`, so changing `h` to `False` breaks `p` with
  nothing flagged. Note the asymmetry — a *definition*'s node does include its
  body's constants, a theorem's does not — so the gap is exactly at the
  declarations early cutoff is about. `Cand` and `Reads` below keep the two
  apart: a candidate carries its own type **and term** references, and the
  closure follows the *export* graph from there.
* **Agreement must cover order, priority and candidate contents.** Comparing
  simp and instance tables by `(name, key)` membership is permutation-blind, so
  a first-match elaborator can differ while every clause holds. `Entry` carries
  priority and `AgreesOn` compares the matching entries *as ordered lists*,
  together with the nodes of the candidates those queries reach, and `looked`
  records ordinary lookups, unfoldings and rejected attempts.

The three parts of D3 and their standing:

1. **Kernel reads.** Exact, once candidates are separated from exports
   (`KernelReadsExact`). C17's `Facts.Fp` supplies the *export* half and its
   laws are proved (standard axioms only, checked); the candidate half is new.
2. **Elaboration reads.** Recorded from the info trees (`ElabReads`), not
   assumed. `ElabFaithful` is all that is left of stage 1's trust point.
3. **New lemmas.** `DiscrMiss`: a theorem added under a key path no recorded
   query could match cannot fire. This is an **obligation on the instance**,
   discharged by `DiscrTree`'s matching being a sound pre-filter — not a theorem
   of this file, since `Discr.covers` here is an arbitrary Boolean function.

**Why this file imports no `Mochi.Facts` module.** `Mochi/Facts/*` links Lean's
elaborator and `spec/lakefile.lean` keeps it out of the `Mochi` library, so that
`mochi log` does not carry Lean. `Node` is deliberately `Facts.Fp.FNode`'s shape
so the intended instance is a renaming.
-/

namespace Mochi.Decl.Reads

open Mochi.Decl.Statements

/-! ## 1. Exports, candidates, and the two different read sets -/

abbrev CName := String
abbrev Hash := String

/-- The **exported** interface of a constant: what a *reader* of it needs. The
hash of its elaborated type, the hash of its body only for what Lean may unfold
(`none` for a theorem, an axiom, an inductive type), and the constants
mentioned. This is `Facts.Fp.FNode`'s shape, and it is deliberately
proof-insensitive. -/
structure Node where
  kind : String
  levels : List String
  stmt : Hash
  body : Option Hash
  deps : List CName
  deriving DecidableEq, Repr

abbrev Env := CName → Option Node

/-- **The declaration being checked**, with its own elaborated type and term.

It is an explicit input and not recoverable from `Env`: for a theorem the
exported node has already dropped the proof, which is the review's first
finding. `termRefs` is what makes `axiom h : True` / `theorem p : True := h`
work — `h ∈ p.termRefs` even though `h ∉ (node p).deps`. -/
structure Cand where
  name : CName
  typeHash : Hash
  termHash : Hash
  /-- Constants its elaborated type references. -/
  typeRefs : List CName
  /-- Constants its elaborated term — body or proof — references. -/
  termRefs : List CName
  deriving DecidableEq, Repr

/-- `a` mentions `b` in the **export** graph (`Facts.Fp.Step`). -/
def Step (E : Env) (a b : CName) : Prop := ∃ nd, E a = some nd ∧ b ∈ nd.deps

/-- **What checking a candidate reads**: its own type and term references, then
what those export, transitively. Starting from the candidate rather than from
its exported node is the fix for the review's finding 1. -/
inductive Reads (E : Env) (c : Cand) : CName → Prop
  | direct {m : CName} : m ∈ c.typeRefs ∨ m ∈ c.termRefs → Reads E c m
  | step {a b : CName} : Reads E c a → Step E a b → Reads E c b

/-- Lean's kernel, abstractly. The candidate is an argument, not something to be
recovered from the environment. -/
structure KernelModel where
  Result : Type
  check : Env → Cand → Result

/-- **(g) Kernel reads are exact.** The kernel's verdict on a candidate is a
function of the candidate and the exports it reads: two environments agreeing on
everything `Reads E c` reaches give the same verdict.

Why it matters: this is the half of stage 1's trust point that is *true*. The
kernel is a pure function of the candidate and the reachable exports, which is
why reads taken at this level cannot be incomplete. con-agua checks the kernel,
so it is provable rather than merely believed.

What changed after review: the quantification is over `Reads E c`, which starts
at the candidate's own `typeRefs` **and** `termRefs`. The earlier version
quantified over reachability from the declaration's exported node, which omits a
theorem's proof references entirely. -/
def KernelReadsExact (K : KernelModel) : Prop :=
  ∀ (E E' : Env) (c : Cand), (∀ m, Reads E c m → E m = E' m) → K.check E c = K.check E' c

/-! ## 2. Early cutoff, as a property of the extractor -/

/-- A declaration's source, split the way the extractor sees it. -/
structure Src where
  kw : String
  /-- Everything up to and including the `:=` or `by`. -/
  sig : List String
  /-- The body or the proof. -/
  body : List String
  deriving DecidableEq, Repr

/-- Elaboration, as far as the read sets are concerned: source to exported node
and to candidate. The intended instance is Lean's elaborator through
`Facts.Fp.nodeOf`. -/
structure Extract where
  node : Src → Node
  cand : Src → Cand

/-- Two sources differ only in the proof of a theorem-like declaration. -/
def ProofOnlyEdit (X : Extract) (s s' : Src) : Prop :=
  s.kw ∈ Statements.proofKinds ∧ s.kw = s'.kw ∧ s.sig = s'.sig ∧
    -- the elaborated TYPE must be unchanged, not merely the signature text. An
    -- unchanged signature can hold inference holes whose elaborated type depends
    -- on the proof — `theorem t : _ := True.intro` against
    -- `theorem t : _ := (Eq.refl (0 : Nat))` (2026-12-20 round-2 review,
    -- finding 2). Restricting the domain is what makes the obligation meetable.
    (X.node s).stmt = (X.node s').stmt ∧ (X.node s).deps = (X.node s').deps

/-- **(h) A proof-only edit changes no exported node.** The obligation on the
extractor that early cutoff rests on, and the one `Facts.Fp.nodeOf` meets: a
theorem's node holds the hash of its **type** and the constants its **type**
mentions, so the proof appears in neither.

What changed after review: the earlier `ProofUnread` compared nodes by the
projection `(kind, levels, stmt, deps)`, dropping `body` for *every* constant —
so two environments differing in a **definition**'s body satisfied its premise,
and the model `K.check E p := (E p).bind Node.body` broke it while satisfying
(g). It was false. This states the real obligation at the extraction boundary
instead, which is also what finding 9 asks for. -/
def ProofExportStable (X : Extract) : Prop :=
  ∀ s s' : Src, ProofOnlyEdit X s s' → X.node s = X.node s'

/-- **(h′) …so a proof-only edit changes no reader's verdict.** Replacing one
constant's source by a proof-only edit of it leaves every *other* candidate's
kernel verdict alone.

Note the quantifier: `c` is a reader, supplied independently of `m`'s source. It
says nothing about the edited declaration itself, whose own verdict of course
may change — that is what re-checking it is for. -/
def ProofOnlyNoReaderFlag (X : Extract) (K : KernelModel) : Prop :=
  ProofExportStable X →
    ∀ (E : Env) (m : CName) (s s' : Src) (c : Cand), ProofOnlyEdit X s s' →
      K.check (fun k => if k = m then some (X.node s) else E k) c =
      K.check (fun k => if k = m then some (X.node s') else E k) c

/-! ## 3. What the elaborator consulted -/

/-- A discrimination-tree key path, as Lean's `DiscrTree` computes for a term's
head-symbol spine. -/
abbrev KeyPath := List String

/-- One entry of an indexed environment extension, **with its selection
metadata**. `prio` is Lean's instance priority; position in the list is the
order within a band. Both are needed: comparing entries by `(name, key)`
membership is permutation-blind, and a first-match elaborator can return a
different term after a permutation (the review's finding 3). -/
structure Entry where
  name : CName
  key : KeyPath
  prio : Int
  deriving DecidableEq, Repr

abbrev Indexed := List Entry

/-- **What a declaration's elaboration consulted**, read off Lean's info trees. -/
structure ElabReads where
  /-- The simp theorems `simp` actually used (`Simp.UsedSimps`). -/
  simpUsed : List CName
  /-- The instances the elaborator synthesised. -/
  instUsed : List CName
  /-- The discrimination-tree key paths its simp and instance queries asked
  about. **The recording must hook the simp procedure, not the tactic
  invocation**: `simp` rewrites terms it produced itself, so a record of the
  initial goal only would make part 3 unsound. -/
  queries : List KeyPath
  /-- Ordinary constant lookups, unfoldings, and attempts that were made and
  rejected. Added after review: without it, agreement covers a queried
  candidate's contents only when they happen to be reachable from the
  candidate's own references. -/
  looked : List CName
  /-- Extensions consulted that are **not** indexed per query: `omega`,
  `decide`, `norm_num`, `aesop`, `grind`, and everything acting before
  elaboration (`macro_rules`, `notation`, `syntax`, `set_option`, reducibility
  attributes). A change to one flags the declaration wholesale. This is the
  design's honest remainder. -/
  coarse : List String
  deriving DecidableEq, Repr

/-- Everything an elaboration runs against. -/
structure Ctx where
  env : Env
  simps : Indexed
  insts : Indexed
  exts : String → Hash

/-- `DiscrTree`'s key-path match, abstractly: `covers q k` says a query filed
under `q` could be answered by an entry filed under `k`. It is a **sound
pre-filter** — it may say yes where the real match fails, never no where it
succeeds.

`covers` here is an arbitrary Boolean function, so every statement below that
uses it is an **obligation on the instance**, discharged by `DiscrTree`'s
soundness, and not a theorem of this file. The earlier version of
`docs/decl-redesign.md` §16 called these "true", which overstated them. -/
structure Discr where
  covers : KeyPath → KeyPath → Bool

/-- The entries a query could reach, **in the order the elaborator sees them**. -/
def matching (D : Discr) (q : KeyPath) (I : Indexed) : Indexed :=
  I.filter (fun e => D.covers q e.key)

/-- Lean's elaborator, abstractly, with what its info trees recorded. -/
structure ElabModel where
  Term : Type
  run : Ctx → Cand → Option Term
  reads : Ctx → Cand → ElabReads

/-- **(k) A new simp lemma that no query could match changes nothing.** Adding a
genuinely new theorem to the simp set under key path `e.key` — a new constant in
the environment *and* a new index entry — leaves the elaboration alone when
`e.key` covers none of the recorded query paths.

What changed after review: the earlier version added only an index entry, while
a real declaration addition also changes the environment; and it did not require
the constant to be new. Both are now premises. -/
def DiscrMiss (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c : Ctx) (cd : Cand) (e : Entry) (nd : Node),
    c.env e.name = none →
    -- the name must be UNOBSERVED, not merely fresh: a recorder may observe its
    -- absence through `looked`, and adding it then changes the result even
    -- though every indexed-query premise holds vacuously (2026-12-20 round-2
    -- review, finding 3)
    e.name ∉ (M.reads c cd).looked →
    (∀ m, ¬ Reads c.env cd m ∨ m ≠ e.name) →
    (∀ q ∈ (M.reads c cd).queries, D.covers q e.key = false) →
    M.run { c with simps := e :: c.simps,
                   env := fun k => if k = e.name then some nd else c.env k } cd
      = M.run c cd

/-- The same for instances. -/
def DiscrMissInst (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c : Ctx) (cd : Cand) (e : Entry) (nd : Node),
    c.env e.name = none →
    -- the name must be UNOBSERVED, not merely fresh: a recorder may observe its
    -- absence through `looked`, and adding it then changes the result even
    -- though every indexed-query premise holds vacuously (2026-12-20 round-2
    -- review, finding 3)
    e.name ∉ (M.reads c cd).looked →
    (∀ m, ¬ Reads c.env cd m ∨ m ≠ e.name) →
    (∀ q ∈ (M.reads c cd).queries, D.covers q e.key = false) →
    M.run { c with insts := e :: c.insts,
                   env := fun k => if k = e.name then some nd else c.env k } cd
      = M.run c cd

/-- Two contexts agree on everything `cd`'s elaboration is recorded to have
consulted.

What changed after review: the matching entries are compared **as ordered
lists** rather than by membership, so a permutation or a priority change is a
difference; the **nodes** of the candidates those queries reach are compared, so
a queried candidate's type cannot change silently; and `looked` is compared, for
ordinary lookups, unfoldings and rejected attempts. -/
def AgreesOnRec (D : Discr) (r : ElabReads) (c c' : Ctx) (cd : Cand) : Prop :=
  (∀ m, Reads c.env cd m → c.env m = c'.env m) ∧
  (∀ q ∈ r.queries, matching D q c.simps = matching D q c'.simps) ∧
  (∀ q ∈ r.queries, matching D q c.insts = matching D q c'.insts) ∧
  (∀ q ∈ r.queries, ∀ e ∈ matching D q c.simps, c.env e.name = c'.env e.name) ∧
  (∀ q ∈ r.queries, ∀ e ∈ matching D q c.insts, c.env e.name = c'.env e.name) ∧
  (∀ n ∈ r.looked, c.env n = c'.env n) ∧
  (∀ x ∈ r.coarse, c.exts x = c'.exts x)

/-- Agreement judged against the record the *left* context produced. Useful at a
single step; **not transitive**, which is why `ChainReachesMain` fixes the
record instead (2026-12-20 round-2 review, finding 4: with coarse values
`(x,y) = (0,0), (0,1), (1,1)` and a recorder that observes `x` exactly when
`y = 0`, A→B and B→C are both clean while A→C is stale). -/
def AgreesOn (D : Discr) (M : ElabModel) (c c' : Ctx) (cd : Cand) : Prop :=
  AgreesOnRec D (M.reads c cd) c c' cd

/-- **(i) THE RESIDUAL ASSUMPTION.** All that is left of stage 1's
`Statements.IfaceComplete`: the elaborator's output depends only on what its info
trees recorded.

Still an assumption and still not provable inside Mochi. What makes it a better
one: the kernel half is now (g), a fact; the record is *auditable*, so a
counterexample is found by re-elaborating rather than by reasoning about Lean;
and its failure is confined to stale detection, never to promotion
(`PromotionSound`). -/
def ElabFaithful (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c c' : Ctx) (cd : Cand), AgreesOn D M c c' cd → M.run c cd = M.run c' cd

/-! ## 4. The read rule and what it buys -/

/-- **The stale rule at D3 granularity**: the negation of `AgreesOn`, so the
flag and the assumption quantify over the same record. -/
def Stale (D : Discr) (M : ElabModel) (c c' : Ctx) (cd : Cand) : Prop :=
  ¬ AgreesOn D M c c' cd

/-- **(l) An unflagged declaration elaborates and checks the same.** Under (g)
and (i), a declaration the rule leaves clean elaborates to the same term and
gets the same kernel verdict in both contexts.

Note which claim this is: **elaboration preserved**, not "it still builds". A
newly selected instance can change a definition's value with both versions well
typed, so "it still checks" is strictly weaker and does not substitute (the
review's finding 5). -/
def FlagSound (D : Discr) (K : KernelModel) (M : ElabModel) : Prop :=
  KernelReadsExact K → ElabFaithful D M →
    ∀ (c c' : Ctx) (cd : Cand), ¬ Stale D M c c' cd →
      M.run c cd = M.run c' cd ∧ K.check c.env cd = K.check c'.env cd

/-- A promoter: which states it may advance a green head to, and the candidates
it checked as evidence. -/
structure Promoter (K : KernelModel) where
  mayPromote : Env → List Cand → Prop
  /-- The declarations the promoted state actually contains. Without this the
  invariant is satisfied by a promoter that checks nothing: `mayPromote E cands
  := cands = []` meets a bound on the supplied list for every environment
  (2026-12-20 round-2 review, finding 5). -/
  inventory : Env → List CName

/-- **(m) Promotion checked the state it promoted.** Whatever a promoter allows,
the kernel accepted every candidate **in that very environment**.

Why it matters, and what changed after review: §16 previously claimed green's
independence from read sets was "a structural property with no proposition to
state". That was wrong — this is the proposition, and it is the one that
survives (i) being false. It mentions no read set, so an incomplete record
cannot weaken it; and it forbids the real failure, promoting on evidence
gathered in a different environment. It does **not** excuse a missed stale flag:
that is `FlagSound`'s job, and the two guarantees are separate. -/
def PromotionSound (K : KernelModel) (acc : K.Result → Bool) (P : Promoter K) : Prop :=
  ∀ (E : Env) (cands : List Cand), P.mayPromote E cands →
    -- the checked candidates cover the promoted state's whole inventory …
    (∀ n ∈ P.inventory E, ∃ cd ∈ cands, cd.name = n) ∧
    -- … and every one of them was accepted in that very environment
    (∀ cd ∈ cands, acc (K.check E cd) = true)

/-- Export-graph reachability from a constant's own node (`Facts.Fp.Reach`). -/
inductive ReachNode (E : Env) : CName → CName → Prop
  | refl (a : CName) : ReachNode E a a
  | tail {a b c : CName} : ReachNode E a b → Step E b c → ReachNode E a c

/-- **(n) Candidate reads cover export reachability, and for a theorem they are
strictly larger.** Everything the export graph reaches from a declaration's own
node, checking that declaration also reads — so the D3 rule flags everything
`Facts.Fp.Flag` would, and cannot regress P1's statement pinning. The converse
fails exactly for theorems, whose node omits the proof: that gap is the review's
finding 1 and the reason `Cand` exists.

What changed on 2026-12-20: the earlier `RefinesExportFlag` concluded `Stale`
from a premise that directly contradicts `AgreesOn`'s first conjunct, so it was
one unfolding. This states the containment the refinement actually rests on,
which is a fact about the two graphs rather than about the definition of
`Stale`. -/
def ReadsCoverExports : Prop :=
  ∀ (E : Env) (c : Cand) (nd : Node), E c.name = some nd →
    (∀ b ∈ nd.deps, b ∈ c.typeRefs ∨ b ∈ c.termRefs) →
    ∀ m, ReachNode E c.name m → m = c.name ∨ Reads E c m

/-- **(n′) …so the rule refines the export-graph flag.** With (n), a change to
anything the export graph reaches is a change to something the candidate reads,
hence a difference in `AgreesOn`'s first conjunct, hence stale. -/
def RefinesExportFlag (D : Discr) (M : ElabModel) : Prop :=
  ReadsCoverExports →
    ∀ (c c' : Ctx) (cd : Cand) (nd : Node), c.env cd.name = some nd →
      (∀ b ∈ nd.deps, b ∈ cd.typeRefs ∨ b ∈ cd.termRefs) →
      (∃ m, ReachNode c.env cd.name m ∧ m ≠ cd.name ∧ c.env m ≠ c'.env m) →
      Stale D M c c' cd

/- **`ObservationsReflexive` was dropped on 2026-12-20**, at Kiran's
instruction. It assumed every field of `Ctx` equal and concluded the
observations agree, which is reflexivity with extra steps. The claim it was
standing in for — an allowed proof-only source edit preserves what other
declarations read — is `ProofExportStable` with `ProofOnlyNoReaderFlag`, where
the content is the obligation on the extractor rather than the equality of two
identical contexts. -/

/-! ## 5. The bridges to the engine, which are still missing

The review's finding 4: conditional lemmas about contexts do not reach the
guarantee an agent sees. Mochi's own C25 work is the standard —
`Decl.staleD_le` and `Agent.land_declS1_of_not_staleD` connect non-staleness to
the store's snapshots, `Decl.staleS_iff` connects the stored encoding to the
predicate, and `Decl.flagsS_ok` connects the returned flags to it. The new
design has none of the three, and `Stored.readKeys` recognises `@decl`, not the
`@iface` encoding of §5. These are the obligations, stated so the gap is on the
record rather than implied by naming the old machinery. -/

/-- **(p) The stored encoding reads back as the keys it means.** The analogue of
`Decl.readKeys_enc` for the `@iface` encoding. -/
def EncodingFaithful {Read Path Key : Type} (enc : Read → Path) (dec : Path → List Key)
    (keys : Read → List Key) : Prop :=
  ∀ r, dec (enc r) = keys r

/-- **(q) The engine's flag is the rule's.** The analogue of `Decl.staleS_iff`
and `Decl.flagsS_ok`: what the landing engine computes from stored footprint keys
is exactly `Stale`. -/
def EngineFlagIsRule {Store : Type} (D : Discr) (M : ElabModel)
    (engineStale : Store → Cand → Bool) (ctxOf : Store → Ctx) (pastOf : Store → Ctx) : Prop :=
  ∀ (s : Store) (cd : Cand), engineStale s cd = true ↔ Stale D M (pastOf s) (ctxOf s) cd

/-- **(r) Non-staleness reaches main, not just the previous step.** The landing
sequence from a change's causal past to main may be many landings long, each
measured against its own past. This is the obligation that no step having
flagged `cd` makes `cd`'s observations agree between the two ends — the
telescoping `Statements.IfaceStableAlongChain` gestures at and this design still
owes. -/
def ChainReachesMain (D : Discr) (M : ElabModel) : Prop :=
  ∀ (chain : List Ctx) (cd : Cand) (a : Ctx), chain.head? = some a →
    -- every step is judged against the record `a` actually stored, not against
    -- each step's own left context
    (∀ i x y, chain[i]? = some x → chain[i+1]? = some y → AgreesOnRec D (M.reads a cd) x y cd) →
    ∀ b, chain.getLast? = some b → AgreesOnRec D (M.reads a cd) a b cd

/-! ## 6. Axioms -/

#print axioms KernelReadsExact
#print axioms ProofExportStable
#print axioms ProofOnlyNoReaderFlag
#print axioms DiscrMiss
#print axioms DiscrMissInst
#print axioms AgreesOnRec
#print axioms AgreesOn
#print axioms ElabFaithful
#print axioms Stale
#print axioms FlagSound
#print axioms PromotionSound
#print axioms RefinesExportFlag
#print axioms ReadsCoverExports
#print axioms EncodingFaithful
#print axioms EngineFlagIsRule
#print axioms ChainReachesMain

end Mochi.Decl.Reads
