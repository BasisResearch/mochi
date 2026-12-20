import Mochi.Decl.Statements

/-!
# D3: exact reads from Lean's own internals (statements)

`docs/decl-redesign.md` §16, board item `K-decl-D3`, decided by Kiran on
2026-12-19. **Statements only**, each a `def NAME : Prop`; nothing is proved
and nothing on the landing path moves.

Stage 1 put the whole dependence of a declaration on its environment into one
assumption, `Statements.IfaceComplete`, and admitted it is false for Lean. D3
splits that single false assumption into three parts with three different
epistemic statuses:

1. **The kernel part is exact and already built.** A declaration's kernel check
   depends on the constants its elaborated type mentions, and for a definition
   its body, transitively. C17's `Mochi.Facts.Fp` already computes exactly that
   (`FNode`: the hash of the elaborated type, the hash of the body *only for
   what Lean may unfold*, and the constants mentioned) and already proves the
   law this needs (`unflagged_same`, `fp_eq_of_unflagged`, `flagged_complete`,
   `flagged_exact`). D3 part 1 is therefore not new theory: it is pointing that
   machinery at every declaration a change read instead of only at pinned ones.
   `ProofUnread` is its early cutoff, and it is *better* than §4's: a theorem's
   node holds the hash of its **type** and the constants its **type** mentions,
   so a proof never enters any reader's environment, whatever the proof text
   did.

2. **The elaboration part is recorded, not assumed.** Lean's info trees say
   which simp theorems were used (`Simp.UsedSimps`), which instances were
   synthesised, and — with the recording this design asks for — which
   discrimination-tree key paths the queries asked about. `ElabReads` is that
   record and `ElabFaithful` is all that is left of the old trust point.

3. **A new lemma flags only what it could match.** `DiscrMiss`: a theorem added
   to the simp set whose key path covers none of a declaration's recorded query
   paths cannot change that declaration's elaboration. `DiscrTree` matching is
   a sound pre-filter, so a miss is a genuine miss. This is what replaces
   "adding one `@[simp]` lemma flags everything in scope".

**Why this file imports no `Mochi.Facts` module.** `Mochi/Facts/*` links Lean's
elaborator and `spec/lakefile.lean` keeps it out of the `Mochi` library on
purpose, so that `mochi log` does not carry Lean. The statements here are
therefore abstract over an environment of `Node`s; the intended instance is
`Facts.Fp.nodeOf` over the `ConstantInfo`s C17 reads from `.olean` files, and
`Node` below is deliberately `Facts.Fp.FNode`'s shape so the instance is a
renaming. That is also what D1 asks for: a derived layer, not a new kind.

**What stays approximate, and why**, is listed in `docs/decl-redesign.md` §16;
`ElabReads.coarse` is where it lives in these statements.
-/

namespace Mochi.Decl.Reads

open Mochi.Decl.Statements

/-! ## 1. The environment the kernel reads -/

/-- A constant's name, as `Mochi.Facts` spells it. -/
abbrev CName := String

abbrev Hash := String

/-- A constant as far as a dependent's kernel check is concerned. Deliberately
`Facts.Fp.FNode`'s shape: the hash of the elaborated type, the hash of the body
**only for what Lean may unfold** (`none` for a theorem, an axiom, an inductive
type), and the constants the type mentions — and the body's too, for a
definition. -/
structure Node where
  kind : String
  levels : List String
  stmt : Hash
  body : Option Hash
  deps : List CName
  deriving DecidableEq, Repr

/-- An environment: the node of each constant, or `none` if it is not there. -/
abbrev Env := CName → Option Node

/-- `a` mentions `b` (`Facts.Fp.Step`). -/
def Step (E : Env) (a b : CName) : Prop := ∃ nd, E a = some nd ∧ b ∈ nd.deps

/-- `a` reaches `b` in zero or more steps (`Facts.Fp.Reach`). -/
inductive Reach (E : Env) : CName → CName → Prop
  | refl (a : CName) : Reach E a a
  | tail {a b c : CName} : Reach E a b → Step E b c → Reach E a c

/-- The node of `m` differs between the two environments (`Facts.Fp.Changed`). -/
def Changed (E E' : Env) (m : CName) : Prop := E m ≠ E' m

/-- Something `p` reaches changed (`Facts.Fp.Flag`). **This is the kernel read
set**: the exact one, not an approximation of one. -/
def Flag (E E' : Env) (p : CName) : Prop := ∃ m, Reach E p m ∧ Changed E E' m

/-- Nodes are well formed: nothing a dependent may unfold is recorded for a
theorem-like constant. An invariant of `Facts.Fp.nodeOf`, which sets
`body := none` for everything but definitions and opaque constants. -/
def NodeWF (E : Env) : Prop :=
  ∀ m nd, E m = some nd → nd.kind ∈ Statements.proofKinds → nd.body = none

/-- Lean's kernel, abstractly: Mochi cannot define it, but con-agua checks it
and `docs/TCB.md` records the trust. -/
structure KernelModel where
  Result : Type
  check : Env → CName → Result

/-- **(g) Kernel reads are exact.** The kernel's verdict on `p` is a function of
the nodes `p` reaches: two environments agreeing on every constant `p` reaches
give the same verdict.

Why it matters: this is the half of the old trust point that is *true*. The
kernel is a pure function of the declaration and the reachable part of the
environment, which is why reads taken at this level cannot be incomplete. Stage
1 had to assume the whole of elaboration behaved this way; D3 only needs it of
the kernel, where it holds. -/
def KernelReadsExact (K : KernelModel) : Prop :=
  ∀ (E E' : Env) (p : CName), (∀ m, Reach E p m → E m = E' m) → K.check E p = K.check E' p

/-- **(h) A theorem's proof is in nobody's read set.** If two environments agree
on every constant's kind, universe parameters, type hash and mentioned
constants, then — nodes being well formed, so theorem bodies are absent on both
sides — they are the same environment, and by (g) every kernel verdict agrees,
however the proofs differ.

Why it matters: this is §4's early cutoff, moved from text to the kernel and
made stronger by the move. §4 had to *decide* which keywords are unfoldable
from the declaration keyword; here a theorem's node simply has no body and its
`deps` come from its type alone, so no proof can reach a reader by any route.
A proof-only landing changes no node at all. -/
def ProofUnread (K : KernelModel) : Prop :=
  ∀ (E E' : Env), NodeWF E → NodeWF E' →
    (∀ m, (E m).map (fun nd => (nd.kind, nd.levels, nd.stmt, nd.deps)) =
          (E' m).map (fun nd => (nd.kind, nd.levels, nd.stmt, nd.deps))) →
    ∀ p, K.check E p = K.check E' p

/-! ## 2. What the elaborator consulted -/

/-- A discrimination-tree key path, as Lean's `DiscrTree` computes for a term's
head-symbol spine. -/
abbrev KeyPath := List String

/-- An indexed environment extension: each entry is a constant and the key path
it is filed under. Lean's simp sets and instance tables are both of this shape. -/
abbrev Indexed := List (CName × KeyPath)

/-- **What a declaration's elaboration consulted**, read off Lean's info trees
(D3 part 2). -/
structure ElabReads where
  /-- The simp theorems `simp` actually used. Lean records these already
  (`Simp.UsedSimps`, what `simp?` prints). -/
  simpUsed : List CName
  /-- The instances the elaborator synthesised. The *chosen* instance is also a
  constant in the elaborated term, so (g) covers it; this field is what makes
  the *rejected* ones visible, which is what a new higher-priority instance
  changes. -/
  instUsed : List CName
  /-- The discrimination-tree key paths its simp and instance queries asked
  about (D3 part 3). A theorem added later can only fire here if its own key
  path matches one of these. -/
  queries : List KeyPath
  /-- Environment extensions it consulted that are **not** indexed per query:
  `omega`, `decide`, `norm_num`, `aesop`, `grind`, and everything that acts
  before elaboration (`macro_rules`, `notation`, `syntax`, `set_option`,
  reducibility attributes). A change to one of these flags the declaration
  wholesale. This field is the design's honest remainder, and
  `docs/decl-redesign.md` §16 says what is in it and why. -/
  coarse : List String
  deriving DecidableEq, Repr

/-- Everything an elaboration runs against. -/
structure Ctx where
  env : Env
  simps : Indexed
  insts : Indexed
  /-- A hash per environment extension that is not indexed per query. -/
  exts : String → Hash

/-- `DiscrTree`'s key-path match, abstractly: `covers q k` says a query filed
under `q` could be answered by an entry filed under `k`. It is a **sound
pre-filter** — it may say yes where the real match fails, never no where it
succeeds — which is the direction this design needs. -/
structure Discr where
  covers : KeyPath → KeyPath → Bool

/-- Lean's elaborator, abstractly, together with what its info trees recorded
for the run. -/
structure ElabModel where
  Term : Type
  run : Ctx → CName → Option Term
  /-- The record of what that run consulted. -/
  reads : Ctx → CName → ElabReads

/-- **(k) A new simp lemma that no query could match changes nothing.** Adding a
theorem to the simp set under key path `k` leaves `p`'s elaboration unchanged
when `k` covers none of the key paths `p`'s queries asked about.

Why it matters: this is the whole of D3 part 3, and the answer to the worst
hole in stage 1. Today a new `@[simp]` lemma appears in no read set at all, so
the only sound rule is to flag every declaration in scope — which is most of
the repository. With the query paths recorded, the lemma flags only the
declarations whose queries it could possibly answer. Because `covers` is a
sound pre-filter, a miss is a genuine miss: the lemma cannot fire. -/
def DiscrMiss (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c : Ctx) (p l : CName) (k : KeyPath),
    (∀ q ∈ (M.reads c p).queries, D.covers q k = false) →
    M.run { c with simps := (l, k) :: c.simps } p = M.run c p

/-- The same for instances: a new instance no query could match changes nothing. -/
def DiscrMissInst (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c : Ctx) (p l : CName) (k : KeyPath),
    (∀ q ∈ (M.reads c p).queries, D.covers q k = false) →
    M.run { c with insts := (l, k) :: c.insts } p = M.run c p

/-- Two contexts agree on everything `p`'s elaboration is recorded to have
consulted: the nodes it reaches, the simp theorems and instances it used, the
entries its queries could reach, and the coarse extensions it touched. -/
def AgreesOn (D : Discr) (M : ElabModel) (c c' : Ctx) (p : CName) : Prop :=
  (∀ m, Reach c.env p m → c.env m = c'.env m) ∧
  (∀ n ∈ (M.reads c p).simpUsed, ∀ k, (n, k) ∈ c.simps ↔ (n, k) ∈ c'.simps) ∧
  (∀ n ∈ (M.reads c p).instUsed, ∀ k, (n, k) ∈ c.insts ↔ (n, k) ∈ c'.insts) ∧
  (∀ n k, (∃ q ∈ (M.reads c p).queries, D.covers q k = true) →
      ((n, k) ∈ c.simps ↔ (n, k) ∈ c'.simps) ∧ ((n, k) ∈ c.insts ↔ (n, k) ∈ c'.insts)) ∧
  (∀ x ∈ (M.reads c p).coarse, c.exts x = c'.exts x)

/-- **(i) THE RESIDUAL ASSUMPTION.** All that is left of
`Statements.IfaceComplete`: the elaborator's output depends only on what its
info trees recorded.

This is still an assumption and still not provable inside Mochi. Three things
make it a much better one than stage 1's. It is *smaller*: the kernel half is
now (g), a fact rather than a hope. It is *auditable*: the info trees say what
was consulted, so a counterexample is found by re-elaborating and comparing,
not by reasoning about Lean. And its failure is *one-sided* — see §16 and
`FlagSound` — because the kernel still runs on main, so a read set that misses
something costs a stale flag that should have fired, never a wrong verdict. -/
def ElabFaithful (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c c' : Ctx) (p : CName), AgreesOn D M c c' p → M.run c p = M.run c' p

/-! ## 3. The read rule, and what it buys -/

/-- **The stale rule at D3 granularity.** `p` is stale between two contexts when
something it is recorded to have read differs: a node it reaches (the kernel
part, exact), a simp theorem or instance it used, an indexed entry its queries
could match, or a coarse extension it consulted. It is exactly the negation of
`AgreesOn`, which is the point: the flag and the assumption quantify over the
same record. -/
def Stale (D : Discr) (M : ElabModel) (c c' : Ctx) (p : CName) : Prop :=
  ¬ AgreesOn D M c c' p

/-- **(l) An unflagged declaration checks the same on main as in the past.**
Under (g) and (i), a declaration the rule leaves clean elaborates to the same
term and gets the same kernel verdict in both contexts.

Why it matters: this is `Statements.IElabSerializable` with its hypothesis
discharged down to (i) alone, and it is the statement the whole redesign exists
to make. Compare stage 1, where the same conclusion needed the entire
elaboration of Lean to be a function of text hashes. -/
def FlagSound (D : Discr) (K : KernelModel) (M : ElabModel) : Prop :=
  KernelReadsExact K → ElabFaithful D M →
    ∀ (c c' : Ctx) (p : CName), ¬ Stale D M c c' p →
      M.run c p = M.run c' p ∧ K.check c.env p = K.check c'.env p

/-- **(j) The stage-1 trust point is recovered, not replaced.**
`Statements.IfaceComplete` asked for elaboration to be a function of the
interfaces read; (g) and (i) together give it, so every statement landed in
change 1899 still applies and none of them had to change.

Why it matters: D2 changed the extractor from the text classifier to the
elaborator, which would be a rewrite if the stage-1 statements had been written
against the classifier. They were written against a *parameter*
(`Statements.Extractor`), so the change of instance costs nothing. This
proposition is the claim that the parameterisation really did its job. -/
def TrustPointSplit (D : Discr) (K : KernelModel) (M : ElabModel) : Prop :=
  KernelReadsExact K → ElabFaithful D M →
    ∀ (c c' : Ctx) (p : CName), AgreesOn D M c c' p →
      M.run c p = M.run c' p ∧ K.check c.env p = K.check c'.env p

/-- **(n) The flag refines the kernel-only flag.** Everything `Facts.Fp.Flag`
reports, the D3 rule reports too: the kernel part of `AgreesOn` is its first
conjunct. So D3 never *removes* a flag the fingerprint machinery would have
raised, and `K-decl-D3` cannot regress P1's statement pinning.

Why it matters: it is the counterpart of `Statements.IStale_le` for the new
rule, and it is the check that caught a real bug in the measurement harness
(`docs/decl-redesign.md` §13) — a refinement statement earns its keep. -/
def RefinesKernelFlag (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c c' : Ctx) (p : CName), Flag c.env c'.env p → Stale D M c c' p

/-- **(o) A proof-only landing flags nobody, at kernel granularity.** If two
contexts differ only in the proofs of theorems — so every node is equal, no
simp or instance entry moved, and no coarse extension changed — then no
declaration is stale.

Why it matters: §13 measured that proof bodies are 32% of declaration lines
across the Lean files Mochi's last 200 landings touched. Under the text
extractor this needed the unfoldable/proof keyword split to be right; here it
falls out of nodes having no proof in them. -/
def ProofOnlyClean (D : Discr) (M : ElabModel) : Prop :=
  ∀ (c c' : Ctx), c.env = c'.env → c.simps = c'.simps → c.insts = c'.insts →
    (∀ x, c.exts x = c'.exts x) → ∀ p, ¬ Stale D M c c' p

/-! ## 4. Axioms

Every statement above is a `def _ : Prop` with no proof. Printed for the
record: no `sorry`, no `axiom`, no `native_decide`. -/

#print axioms KernelReadsExact
#print axioms ProofUnread
#print axioms DiscrMiss
#print axioms DiscrMissInst
#print axioms AgreesOn
#print axioms ElabFaithful
#print axioms Stale
#print axioms FlagSound
#print axioms TrustPointSplit
#print axioms RefinesKernelFlag
#print axioms ProofOnlyClean
#print axioms NodeWF

end Mochi.Decl.Reads
