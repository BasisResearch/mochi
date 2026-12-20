# The per-declaration redesign: declaration-level read sets

Board item `K-decl-read-write-sets` (Kensa's request 4, filed as change 1884).

**Scope, as decided by Kiran on 2026-12-19.** This item claims the **staleness**
gain only (D4). The merge criterion it was filed with — "replaying Kensa's
L367/L374 gives fewer file conflicts than today's three" — was measured
unachievable by any write-set granularity and moved to proof-irrelevant merge
(P4) plus `K-overlap-warnings`; §14 is that measurement. The declaration layer
is **derived over `Lines`**, with no new store kind (D1), and its fingerprints
come from the **Lean elaborator**, not from the text classifier (D2) — §16 is
that design, and it supersedes the classifier-first proposal §4 and §11 were
written around. §12's predictions were written before any of this was measured;
§13 and §14 are what replaced them.

**Status: statements only.** Nothing on the landing path changes and no existing
statement changes. `spec/Mochi/Decl/Statements.lean` and
`spec/Mochi/Decl/Reads.lean` hold them, each as a `def NAME : Prop`, type-checked
with no `sorry`. Both were **revised on 2026-12-20** after a specification review
found seven of them false, vacuous or about a different guarantee; the response
is `~/.cache/mochi-lead-briefs/DECL-review-response.md` and each change is noted
in the statement's own docstring.

## 1. Why the existing declaration work is not enough

C25 already gives staleness per declaration: `StaleD` (`Decl/StaleD.lean`) with
tight edges (`Decl/Edge.lean`), reads stored as `@decl` read paths
(`Decl/Stored.lean`) so the landing engine stays path-level, and same-place
inserts ordered by landing (`Decl/Order.lean`). All of it is keyed on a
declaration's **line span**: its lines, plus every line the graggle orders
between its first and last.

Two things that buys us, and three it does not.

It buys: a reader of declaration `u` is no longer flagged because someone
edited the lemma above it (`edgeAtoms`), and on 112,129 brute-forced landings
24,586 path-stale landings are not `StaleD`.

It does not buy:

1. **Early cutoff.** A proof-only change to `theorem t` rewrites lines inside
   `t`'s span, so every change that read `t` is flagged — even though no
   dependent's elaboration can see a proof term, because `Prop` is
   proof-irrelevant. How much this costs is a hypothesis, not a measurement:
   12.2% of landings on Mochi's store are stale and 231 of the 661 carrying a
   read set (35%) are, but nobody has measured how many of those flags pointed
   at a real semantic interaction, and the survey says so explicitly. §13
   measures the headroom instead: proof bodies are 32% of declaration lines
   across the Lean files the last 200 landings touched, but 13% on the files
   more than one landing wrote.
2. **Identity that survives the diff planner.** A span is a list of line ids,
   and line ids are chosen by `lcsPairs`. Kiran's `DiffPlans.provenance` shows
   two equally long valid alignments of `[A₇,A₈] → [A]` that delete *different*
   line ids (8 and 7). So a span — and with it today's stale witnesses and
   blame — is a function of an unspecified heuristic, not of what the agent
   did.
3. **A read set that is not the import closure.** The stored read set is still
   one entry per path the agent opened. On Mochi's own store the median read
   set is 415 paths and the largest 2,358; 35% of landings carrying a read set
   are stale. `land_cost` grows linearly in `|reads|`, so the cost bound grows
   with the import closure too.

## 2. What a declaration unit is

For a `.lean` path the parser handles, `Search.fileDecls` already partitions the
file. Keep that partition and name it:

- A **declaration unit** is one named declaration — `theorem`, `lemma`, `def`,
  `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque` —
  together with the doc comment and attribute lines the parser attaches to it
  (`Search.Decl.ids`).
- A **context unit** is a maximal run of everything else: `import`,
  `namespace`/`section`/`end`, `open`, `variable`, `universe`, `set_option`,
  `attribute`, `macro`, `macro_rules`, `notation`, `syntax`, `example`,
  anonymous `instance`, `mutual`, module docstrings, and comments between
  declarations.

Context units are **not** split further. They keep today's line behaviour and
conflict exactly as today. That is deliberate: they are precisely the commands
that can change how later code elaborates without naming it, and `Decl/Order.lean`
already draws the same line (`plainBlock`).

## 3. How a unit is identified across edits

Not by its lines. A declaration unit's key is

```
DKey := (file key, fully qualified name, ordinal among same-named units)
```

The qualified name is `Search.Decl.name`, already qualified by the parser's
namespace stack. The ordinal is 0 in every legal Lean file and exists only so
that a key is total on mid-edit files with a duplicated name.

A key is therefore a function of the file's **text**, not of the alignment the
diff planner picked. That is the fix for `DiffPlans.provenance` at the level
that matters: the two alignments of `[A₇,A₈] → [A]` give different line ids but
the *same* declaration keys, so the declaration read and write sets are
identical under either plan. A rename is a key deleted and a key inserted, not
a line-identity question.

Line identity still decides blame *inside* a unit, so the canonical tie-break
of §7 is still wanted; it is now the only thing that needs it.

## 4. The interface hash

For a unit `u`, `ifaceOf u` covers, in this order:

| part | why |
|---|---|
| the declaration keyword (`theorem` vs `def`) | a `def` may be unfolded by a dependent; a `theorem` may not |
| the fully qualified name | renaming breaks every user |
| the namespace and the `open`s in force (`Decl.ns`, `Decl.opens`) | the same text elaborates differently under a different scope |
| the attribute words (`@[simp]`, `@[instance]`, `@[grind]`, …) | these change how *other* declarations elaborate |
| the signature: everything up to and including the `:=` or `by` | the statement or the type |
| the body, **only if the keyword is unfoldable** | a `def`'s value is visible to dependents through unfolding; a `theorem`'s proof term is not |

`unfoldable kw := kw ∉ ["theorem", "lemma", "axiom"]`.

The split is sound in one direction and honest in the other:

- **Sound** for proof terms. A dependent's elaboration cannot observe the proof
  term of a `theorem`, because `Prop` is proof-irrelevant and a proof's
  unfolding never changes a type. Data-carrying declarations — `Decidable`
  instances, `structure` projections — are `instance`/`def`/`structure`, which
  are on the unfoldable side.
- **Not complete** in general; see §8. A `@[simp]` lemma added as a *new*
  declaration is not in anybody's read set, yet it changes how a proof that
  calls `simp` elaborates.

The hash is derived data (G7): anyone can recompute it from the text, which is
why the statements are written against `ifaceOf` as a *definition* and not an
oracle. The stored key is its SHA-256; Mochi already has that hash proved equal
to FIPS 180-4.

## 5. Read sets, write sets, staleness

**Read set.** A change's read set becomes a list of `(DKey, Iface)` pairs —
"I elaborated against declaration `d`, whose interface was this" — plus plain
paths for everything else (non-Lean files, and Lean files the parser could not
handle). `Iface` is an `Option`: `none` means "`d` was absent", which is a real
thing to have read, because a declaration appearing can shadow a name.

**Write set.** A landing's *interface writes* at a Lean path are
`{(d, before), (d, after)}` for every key `d` whose interface changed, and
**nothing at all** for a key whose interface is unchanged. Both sides are
written so that a reader of the old interface and a reader of the new one are
both flagged; two changes that independently produce the same interface still
flag each other, as they do today.

**Staleness.** A change is stale when a landing it did not see wrote an
interface pair it read. Writing nothing for an unchanged interface *is* the
early cutoff of "Build systems à la carte": a proof-only landing writes no
interface pair, so no reader of that theorem is flagged (§6, statement (d)).

**Through the engine, unchanged.** This follows `Decl/Stored.lean` exactly: the
pairs are stored as read *paths* of the form

```
"@iface" :: name… :: "" :: hash :: "" :: file key
```

and read back as footprint keys by a `readKeys`-style decoder, so
`Generic.landFlags` and the whole indexed landing engine stay path-level and no
existing statement moves. This is the migration-cheap route and it is a
deliberate departure from survey proposal B, which proposes a new `LeanDecls`
kind; see §9, choice 1.

## 6. Merge

The file is modelled in two layers, as in the survey's transfer 2:

- the **base** is the list of unit keys in file order;
- the **fibre** over each key is the existing `Lines` kind on that unit's lines.

If the base merge is clean — no name conflict, no order conflict — the file's
merge is computed fibre by fibre, and the file's document is the concatenation
of the per-unit documents in base order. That is statement (a): where the
per-declaration merge commits to a result, it is the document today's line
merge gives. Nothing weakens `graggle_iff_spec`; it is applied in each fibre.

Two changes writing **different** declaration keys therefore merge with no
conflict, in either order (statement (b)). That is the done-when of the board
item. Whether it *applies* to Kensa's L367 and L374 is the open question: the
replay has to show that their conflicts in `Isa.lean`, `BufSeg.lean` and
`Prod.lean` are between different declarations. I have not seen those changes —
they need Kensa's store copy (§12) — so this is the experiment's hypothesis,
not a fact I am asserting.

What falls back to lines, unchanged:

- non-Lean files, and `.lean` files the parser cannot partition (a parse
  failure, a `mutual` block, declarations produced by a `macro_rules`): the
  whole file stays one `Lines` document, path-level reads, today's conflicts;
- **context units**: line-level, conflicting as today;
- two changes writing the **same** declaration key: the fibre's `Lines` merge,
  i.e. today's graggle semantics inside the unit (proof-irrelevant merge for
  two different proofs of one pinned statement is P4, a separate item);
- two new declarations inserted at the same place: `Decl/Order.lean`'s rebase,
  gated by `plainBlock`, as already decided in C25-D3.

## 7. The two DiffPlans findings

**`provenance` (line identity depends on the planner).** The declaration layer
does not read line identity: keys come from text (§3), interfaces come from
text (§4). Statement (f4) says this in the form that can fail: two
**unit-stable** planners touch the same set of declaration units. Not *any*
validated plan — that stronger claim is false, and `UnitStable` exists precisely
because canonicality is not enough (2026-12-20 review, finding 6). So
per-declaration staleness stops being a function of `lcsPairs` only for planners
that meet that obligation.

For blame *inside* a unit, which still needs line identity, statement (f2) pins
a canonical planner: among the longest valid alignments, the lexicographically
least **in both components**. Base indices alone do not determine the alignment —
for `[A] → [A,A]` the two longest valid plans have the same base indices, so each
is below the other and two canonical planners may differ. That was proved against
the review (`leLexFst_cannot_separate`), and the target index is now part of the
order. On `[A₇,A₈] → [A]` the choice is `[(0,0)]`, which keeps line 7 and deletes
line 8 — a choice, but a *specified* one. (f2′) says any two planners meeting the
condition agree and (f2″) that one exists, so blame is reproducible by anyone (G7).

**`churn` (a valid empty plan churns an unchanged line).** Statement (f1)
lifts `keepUnchanged`/`guarded` to declarations, and (f3) carries it per unit:
under a **valid, unit-stable** planner, a unit whose text is unchanged keeps
every line id and emits no operation that touches it — hence no interface write,
hence no dependent flagged. Both premises are load-bearing: without validity the
emitter discards the plan and replaces the file wholesale. Note the
order of quantifiers: this is **false** for an arbitrary validated plan, which
is exactly what `churn` exhibits, so the canonical condition is doing work.

## 8. Cost

`land_cost` is today `9·(1 + |deps| + |reads| + |writes| + absorbSize)`, with
`|reads|` the import closure (median 415, max 2,358 on Mochi's own store; the
landing that added this document reported 971).

With interface read sets, `|reads|` counts declarations instead of paths. **That
is not automatically smaller**, and §13 measures why: a path holds about 11
declarations, so keying finer multiplies the count unless the change touches few
of them. On Mochi's four largest recent Lean landings the declaration read set is
*larger* than the path one. What does shrink, by two orders of magnitude, is the
read set of a change that touches **one** declaration: a median of 5
declarations against a median 612-path import closure.

So the claim worth making is not about size. It is about the shape of the bound:
the planning work is

```
k · (|Δ| + Σ_{d ∈ writes} |dependents(d)|)
```

— the size of the change plus the touched declarations' dependents, with no term
for the import closure at all. Statement (e) is that bound and (e′) is what makes
it falsifiable: adding an import whose declarations the change does not read
leaves the planning cost unchanged. Today that is false; the read set grows by
every path in the new closure. The dependents term is heavy-tailed (§13): median
1, but 3,731 for `Mochi.Impl.R`, so a change to a core type is expensive under
any granularity.

This is a bound on *planning*, not on `status`, `refresh` or `resolve`. Those
are board item `K-cost-bounds-all-ops`.

## 9. Migration

Old line-level history stays valid, by construction:

1. **No stored data changes.** Declaration units are a *view* of the same
   `Lines` operations, as `Search.Decl.ids` already is. `kindOf` keeps `.lean`
   on the `Lines` kind.
2. **Old changes keep their old flag.** A change whose stored reads contain no
   `@iface` entry gets exactly today's per-path flag. This is the analogue of
   the proved `Stored.staleS_old`, and it is why the flags table's existing
   rows stay the engine's own.
3. **Interfaces are recomputable.** They are derived data, so the index can be
   built for the whole history at any time and rebuilt after a parser change.
4. Order of work, after Kiran's review: the statements (this stage) →
   brute-force checkers (`tools/decl_iface_check.py`) → the proofs → the
   extractor and the `@iface` encoding → `land` storing them → the flags.

## 10. What this does **not** solve

Stated plainly, because the design shifts what staleness means.

- **Completeness is false for Lean.** Adding a `@[simp]` lemma, an `instance`,
  a `notation`, a `macro_rules` case or an `attribute` changes how a proof
  elaborates without being in anybody's read set. No read-set design keyed on
  what was *read* can see that. Consequences: stale flags become **advisory
  and precise**; the *guarantee* has to be the green head (`K-green-head`), and
  the green invariant must not depend on read sets being complete. Statement
  (c) names this as an explicit hypothesis, which is the trust point.
- Tactic-level dependence beyond interfaces: `decide`, `rfl` at a reducibility
  setting, `omega`'s preprocessing, elaboration order, auto-bound implicits.
- Context units still flag coarsely: editing a `variable` or an `open` changes
  the scope of every declaration after it in the file, so every one of their
  interfaces changes. Sound, and deliberately coarse.
- Whole-file reordering, `mutual` blocks, and declarations generated by macros
  fall back to lines.
- It does not help two agents editing the **same** declaration. That is P4.
- It does not bound `status`, `refresh`, `resolve`, `workspace rm` or `gc`.
- It does not make Lean's elaborator report its reads. Until C17's in-process
  elaborator does, interfaces come from C9's line classifier, which is a
  text-level approximation of what Lean sees.

## 11. The open choices for Kiran

1. **A new `LeanDecls` kind, or a derived layer over `Lines`?** The survey
   proposes a kind. I recommend the derived layer (§5): it keeps every existing
   statement, needs no store migration, and matches what C25-E already built.
   The cost is that the *merge* stays line-level, so statement (a) is about
   agreement rather than about a different algorithm; a true fibred kind would
   make per-declaration merge primitive and would let the base carry name
   conflicts directly.
2. **Where the interface comes from: the text, or the elaborator?** Written
   against C9's classifier (text) it ships now and is recomputable by anyone.
   Written against C17's in-process elaborator it is the real thing, but it
   makes the gate depend on Lean. I propose text now, elaborator later, with
   the statements written so the extractor is a parameter.
3. **Does the interface include attributes of *other* declarations?** It
   cannot, and that is the completeness hole. The alternative is to add a
   per-file "scope interface" — the hash of every context unit — to every
   declaration's read set, which closes `@[simp]`-addition at the cost of
   making every context edit flag the whole file. I have left it out; it is one
   line to add if Kiran wants soundness over precision.
4. **Should `(d, none)` reads be recorded?** Recording "I saw that `d` did not
   exist" catches shadowing but means every change reads a potentially large
   set of absent names. I propose recording it only for names the change's text
   actually mentions and the elaborator did not resolve.
5. **Does the ordinal in `DKey` need to exist?** It is only for mid-edit files
   with a duplicated qualified name. Dropping it makes `DKey` simpler and makes
   such a file fall back to lines.

## 12. A falsifiable experiment

The point is to measure, before any of this is implemented, whether
declaration-level sets actually cut flags and conflicts.

**The arms, corrected.** The first draft of this section varied the read set's
*content* and its *granularity* at the same time, which confounds them. Hold
the content fixed — the declarations a change actually used — and vary only the
granularity at which it is keyed:

| arm | a read is keyed at | stale when an unseen landing |
|---|---|---|
| F | the **path** of each used declaration | wrote that path (today) |
| S | the **line span** of each used declaration | touched a line of that span (`StaleD`, with `edgeAtoms`) |
| I | the **interface** of each used declaration | changed that interface |
| I− | the same, with the proof body **in** the hash | changed that interface |

I− is the control that isolates early cutoff. If I and I− agree, the
unfoldable/proof split of §4 is buying nothing and the design is wrong.

**Workloads.**

- **W-M**: Mochi's own last 200 landings (1699–1898), replayed from a clone of
  the store. Needs nothing from anyone; §13 reports what it says so far.
- **W-K**: Kensa's landings 367–374. The store is public
  (`mochi clone https://mochi.kirancodes.me/kensa kensa-store`); the replay
  scripts and workspace names come from the Kensa coordinator. This is the
  board item's done-when.

**Measures,** per arm: stale flags, conflicted flags, file conflicts, read-set
size (median and max), and — for W-M, where Lean can be run — whether a flagged
landing actually failed to build on main at that point, giving precision and
recall against the build.

**Predictions, each able to fail.**

1. On W-K, arm I gives **fewer than three** file conflicts on 367/374 (today: 3).
2. **For a change that touches one declaration**, arm I's read set is under 20.
   (The first draft said this of *every* landing, without the antecedent. §13
   shows that version is false, and why.)
3. On W-M, arm I flags **at most half** as many landings stale as arm F, with no
   landing that failed to build on main left unflagged — recall 1.0 on this
   sample.
4. Arm I flags strictly fewer than arm I−, and the difference is mostly
   proof-only landings.
5. Arm I flags no landing that arm S leaves clean (I refines S), since an
   interface change implies a span change. A counterexample would be an
   extractor bug, and is worth hunting deliberately.

**What a "no" would mean.** If (2) holds but (3) fails — fewer flags, but a
missed build failure — then interface hashes are precise and unsound, and the
design must ship advisory with the green head as the guarantee, which is what
§10 already says. If (1) fails the merge side is the problem, not the read-set
side, and the fibred kind of §11 choice 1 becomes necessary rather than
optional.

## 13. First results on W-M, and a prediction that failed

Measured on a clone of the production store (1,898 changes) and the tree at
1898. The harness (`tools/decl_measure/`) is a Python port of
`Search.fileDecls` plus §4's interface hash. It is **differentially tested
against `Search.fileDecls` itself** (`DeclDump.lean` + `diffcheck.py`): on 14
files covering 335 declarations — including `Search/Lean.lean`, the extractor
itself, and the attribute-heavy `Disk/Mmap.lean` and `Disk/HeadRead.lean` — the
port agrees exactly on every declaration's name, kind, `line` and line count.
The test cannot cover the port's two extensions, attribute words and the
signature/body split, because `Search.Decl` records neither; those stay
unverified until the extractor itself provides a reference.

### How far the redesign can reach

Of the last 200 landings, **60 (30%) touch a `.lean` file at all**; 125 touch
none; 15 write only inodes no longer live at head, so the upper bound is 38%.
Of the 239 `.lean` files those landings touched, only **27 were written by
more than one landing** in the window — and that set is the *only* place
per-declaration merge can act. Two of its six busiest members,
`spec/Mochi.lean` (5 landings) and `spec/lakefile.lean` (3), have **no
declarations at all**: they are pure context units, so they get nothing from
this design and keep today's conflicts. The busiest, `spec/Mochid.lean`, has
208 declarations across 4,537 lines and was written by 13 of the 200 landings:
that one file is where the redesign would pay for itself.

### The headroom for early cutoff

Across the 239 touched files, 75% of lines are inside declarations and 25% are
context units. Of the declaration lines, 31% are signatures, **32% are proof
bodies** and 37% are `def`/`structure` bodies — so early cutoff makes 24% of
all Lean lines invisible to dependents. But on the 27 multi-landing files, the
files that matter for merge, proof bodies are only **13%** of declaration lines
and 10% of all lines. Mochi's own recent Lean work is definitions and
signatures, not proofs. Early cutoff therefore has materially less headroom on
Mochi's store than a proof-heavy repository would, which raises rather than
lowers the value of the Kensa replay for prediction 4.

### Read sets, and a bug the refinement check caught

**The first version of these numbers was wrong, and statement (c0) is what
found it.** Resolving a declaration's tokens against *every* declaration name in
the repository is not an approximation of Lean's name resolution, it is a
different thing: 133 files here declare something called `main`, so every local
variable or binder named `main`, `mem`, `f` or `d` resolved to an unrelated
global. The symptom was arm I flagging landings arm F did not — a measured
failure of (c0), `IStale → Stale`. Two fixes, both of which the design already
implies: resolve a token only against the import closure of the file it is
written in, and key a read on `(file, name)` — the `DKey` of §3 — not on the
name alone. With both, the refinement holds with **zero** violations across all
60 landings, which is the first thing in this document that (c0) has earned.

That bug is also an argument for Kiran's D2/D3 direction (§16). A text
classifier cannot tell a bound variable from a global constant; the elaborator
knows the difference for free, and never had this failure mode.

Corrected, with 26,514 declarations across 2,516 files:

| quantity | median | mean | p90 | max |
|---|---|---|---|---|
| declarations named by **one** declaration (arm I, one-declaration change) | 3 | 4.9 | 11 | 95 |
| dependents of **one** declaration (the other term of bound (e)) | 1 | 4.9 | 7 | 3,655 |
| import closure of a `.lean` file a landing wrote (arm F) | 612 | 565 | — | 981 |
| arm I summed over every declaration in the files a landing wrote | 204 | — | — | 1,066 |
| the files those declarations live in | 66 | — | — | 274 |

Read the last three rows together. For a change touching **one** declaration the
read set is about 3 declarations against a 612-path closure. But Mochi's
landings rewrite whole files, and the union over every declaration in them is
204 keys — in 66 distinct files. So the honest statement is the conditional one:
**declaration granularity does not shrink a read set by itself.** A path holds
about 11 declarations, so keying finer multiplies the count unless the change
touches few of them. §8 claims the shape of the cost bound rather than the size
of the read set for this reason. The dependents term is heavy-tailed: median 1,
27% of declarations have none, but `Mochi.ChangeId` has 3,655, so a change to a
core type is expensive under any granularity.

### Stale flags: granularity alone removes 30%

All 60 Lean landings, same history, no sampling and no store replay. Arm
I-upper is an upper bound on arm I: a real arm I flag also needs the unseen
landing to have changed the **interface** of a declaration the reader used,
which needs the texts. So the gap below is the effect of *granularity alone*,
and the gap between it and the sampled arm I is the effect of *early cutoff*.
Separating the two is the point.

| arm | reads keyed at | flagged stale |
|---|---|---|
| F | the path (today: the import closure of the files written) | **20 / 60  (33%)** |
| I-upper | the declaration key `(file, name)` | **14 / 60  (23%)** |

Granularity alone removes **6 of the 20 flags, 30%**. Arm F's 33% is itself a
check on the reconstruction: the survey measured 35% on the whole store. Median
witnesses per flagged landing is 2 in both arms, so the flags that remain are
not concentrated in one noisy landing.

### Still to do on W-M

Arms S, I and I− need, per landing, the file text *before* and *after* it,
which `GET /api/forge/file-at/C/F` gives (3.7 s per call, about 586 calls for
the 293 (change, file) pairs). That collection is deferred: the production
server was saturated and returning 503s while several agents' landings and
refreshes queued, and 586 polite calls would have made it worse. The
server-free alternative is a small Lean driver over the local clone, since
`mochi show`, `blame` and `history` all refuse to answer without `--remote`.

## 14. W-K: the board item's done-when is not met, and why

Measured on a clone of the kensa store with `mochi show --at N PATH`, which
answers from a local store with no server call and no landing. The Kensa
coordinator's facts (relayed by the lead): L367 by kensa-bufseg, newest dep 339;
L374 by kensa-core, newest dep 350, hand-merged onto 351. Bases 339 and 350
**agree exactly** on all three files (zero declarations differ), so the
comparison below is exact rather than approximate.

### The result

| file | decls | L367 changed | L374 changed | both | verdict |
|---|---|---|---|---|---|
| `lean-core/Kensa/Dom/BufSeg.lean` | 239 | 49 | 31 | **28** | conflict |
| `lean-x64/Kensa/X64/Isa.lean` | 61 | 9 | 3 | **1** | conflict |
| `lean-x64/Kensa/X64/Prod.lean` | 34 | 17 | 6 | **2** | conflict |

Today: three file conflicts. Under per-declaration write sets: **three file
conflicts.** The done-when of `K-decl-read-write-sets` — "367/374 replayed gives
fewer file conflicts than today's three" — **is not met by this design.**

### Why, precisely

The two landings did not edit different declarations that happen to share a
file. They edited the *same* declarations. Of the 31 declarations both sides
touched, 19 are `def`s and 12 are theorem-like; of the theorem-like, 8 kept the
same statement on both sides.

Looking at the smallest case makes the shape clear. `Kensa.X64.effX` is one
`def` of about 100 lines, a single pattern match over instructions. L367 added
`leaRip` and `.bmt` arms; L374 rewrote `.subRR`/`.addRR`, added `.le`/`.g`, and
split `.sh` out. Two agents adding **different arms of the same match**, in
adjacent line ranges.

So for this pair the declaration is the *wrong* unit, and not because it is too
fine — because it is too **coarse**. Line merge already works at a finer
granularity than a declaration; it conflicted because the two edits landed in
adjacent lines, not because it could not tell declarations apart. Keying write
sets per declaration cannot turn three conflicts into fewer when all three
conflicts are inside single declarations.

### What would actually have helped

- **8 of the 31** are theorems whose statement both sides kept and whose proofs
  differ. Proof-irrelevant merge (P4, `design.md` §2b) resolves exactly those.
  It is a different item and does not depend on this one.
- The other **23** are genuine semantic overlap — two agents changing the same
  definition. No version control granularity resolves that; it is a
  coordination problem, which is `K-overlap-warnings` (warn the second agent
  *before* it starts) rather than a merge problem.
- Sub-declaration structured merge (T6) would separate the `effX` arms, but
  that is a much larger piece of work than this redesign and its conflict model
  is not proved.

### What this does *not* overturn

This measures **conflicts** on one pair of landings. It says nothing against the
staleness half of the design — early cutoff, interface hashes, and the
`IStale`/`ProofOnlyNotStale` statements — which is about *flags*, not merges, and
which §13 has yet to measure on W-M. It is evidence that the *merge* half of
proposal B was oversold, and that the board item's done-criterion was written on
an assumption nobody had checked: that L367 and L374 touched different
declarations. They did not.

Recommendation: re-scope `K-decl-read-write-sets` to the staleness claim, which
is where the measured headroom is, and move the L367/L374 criterion to P4 plus
`K-overlap-warnings`. Filed for Kiran as `K-decl-D4`.

## 15. A false alarm caught in the act

While this document was being landed, change **1909** — which writes
`docs/decl-redesign.md` and `tools/decl_measure/` and **no `spec/` file at all** —
came back `flags: stale`. The witness was change 1906 (itemsc), which wrote
`Forge/Thin.lean`, `Foot/ForgeRead.lean`, `Forge/Api.lean` and
`Remote/FlatReads.lean`. Mochi reported the path honestly:

```
build graph: 829 imported file(s) added to the read set
stale through imports: spec/Mochid.lean -> spec/Mochi/Remote/HistoriesP.lean
                    -> spec/Mochi/Forge/Fast.lean -> spec/Mochi/Forge/Thin.lean
```

The only Lean file 1909 adds is `tools/decl_measure/DeclDump.lean`, one
`def main` that names `Mochi.Search.fileDecls`, `IO.FS.readBinFile`,
`IO.println`, `List.range` and nothing else. Its single `import` pulled the
package's build graph — 829 files — into the read set, and four of those files
moved.

Under arm I the read set is those few declarations. Change 1906 changed the
interface of none of them: `Forge.Thin`, `Foot.ForgeRead`, `Forge.Api` and
`Remote.FlatReads` are not in `main`'s read set at any granularity, and nothing
`main` names went near them. So arm I calls 1909 **clean**, and today's rule
calls it stale and costs a `refresh` and a `resolve` on a six-file
documentation change.

This is not a new argument; it is the 35%-of-landings figure happening once,
observably, with the witness named. It is worth recording because it is the
clearest case the design can claim: the change touched no declaration anyone
reads, the staleness came entirely from the import closure, and the cost was
two extra round trips against a server that was already saturated.

It also marks the boundary. 1906 *did* change `Forge.Api.editsOut`'s definition
and add `opOut` and `withOps`. Any landing that really does read
`Forge.Api.editsOut` should be flagged, and under arm I it still is — an
interface changed. The redesign is trying to separate those two cases, and this
pair is one of each.

## 16. D3: exact reads from Lean's own internals

Kiran's decisions of 2026-12-19 settle §11: **D1** the derived declaration layer
over `Lines`, no new store kind; **D2** fingerprints from the **elaborator**,
not the text classifier, because Mochi already pins and runs Lean v4.34.1 and
C17 already reads its `Environment`; **D4** this item claims the staleness gain
only. **D3** rejects the advisory-flags escape hatch of §10 and asks for Lean's
internals to be used instead. This section is that design. Statements:
`spec/Mochi/Decl/Reads.lean`. Nothing is implemented yet.

### The first thing to say is that part 1 already exists

C17 built it. `Mochi/Facts/Fingerprint.lean` represents each constant as an
`FNode` — the hash of its elaborated type, the hash of its body **only for what
Lean may unfold**, and the constants its type mentions (and its body's, for a
definition) — reads one off a `ConstantInfo` without elaborating anything, and
proves `unflagged_same`, `fp_eq_of_unflagged`, `flag_symm`, `flagged_complete`
and `flagged_exact`. Its own docstring already says the thing this redesign
wanted: *"a proof-only landing changes no node, so nothing is flagged."*

It is used today for one purpose, P1 statement pinning: is a *pinned* statement's
meaning still the same? D3 part 1 is not new theory. It is pointing the same
machinery at **every declaration a change read**, not only the pinned ones.
That is a smaller piece of work than §5 assumed and it arrives with its laws
already proved — checked, not taken from the docstring:

```
'Mochi.Facts.Fp.unflagged_same'      depends on axioms: [propext, Classical.choice, Quot.sound]
'Mochi.Facts.Fp.fp_eq_of_unflagged'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Mochi.Facts.Fp.flagged_complete'    depends on axioms: [propext, Classical.choice, Quot.sound]
'Mochi.Facts.Fp.flagged_exact'       depends on axioms: [propext, Classical.choice, Quot.sound]
'Mochi.Facts.Fp.flag_symm'           depends on axioms: [propext, Classical.choice, Quot.sound]
'Mochi.Facts.Fp.unflagged_fwd'       depends on axioms: [propext, Classical.choice, Quot.sound]
```

Standard axioms only, no `sorry`.

It is also *better* than the text fingerprint of §4. §4 had to decide which
keywords are unfoldable and hash the body only for those — a rule about syntax.
A node carries the hash of the elaborated **type** and the constants the **type**
mentions; for a theorem there is no body field at all. So no proof can reach a
*reader* by any route, whatever the proof text did, and the unfoldable/proof
split stops being a judgement call. `ProofExportStable` states it.

**But "part 1 already exists" is only half right, and the other half is the
2026-12-20 review's first finding.** `FNode` answers *what a reader of this
declaration needs* — the exported meaning, correctly proof-insensitive. It does
not answer *what checking this declaration reads*, and for a theorem those differ:
`nodeOf` builds a theorem's node from its **type** alone, so with
`axiom h : True` and `theorem p : True := h` the node of `p` never mentions `h`,
and changing `h` to `axiom h : False` breaks `p` with nothing flagged. The
asymmetry is exactly where early cutoff lives: a **definition**'s node *does*
carry its body's constants, a theorem's does not.

So D3 needs both halves. `Cand` carries a declaration's own type **and term**
references and `Reads` closes over the export graph from there, which is what
`KernelReadsExact` now quantifies over. C17 supplies the export half, proved; the
candidate half is new work.

### What becomes exact

**Kernel reads (part 1).** `KernelReadsExact`: the kernel's verdict on `p` is a
function of the nodes `p` reaches. This is the half of §10's trust point that is
*true* rather than hoped for — the kernel is a pure function of the declaration
and the reachable environment, which is why reads taken at this level cannot be
incomplete. con-agua checks the kernel, so it is in principle provable rather
than merely believed.

**Used simp theorems and instances (part 2).** Lean already records which simp
theorems fired (`Simp.UsedSimps` — what `simp?` prints) and the synthesised
instance is a constant in the elaborated term, so part 1 covers *which* instance
was chosen. `ElabReads.instUsed` adds what part 1 cannot see: that instance
resolution was consulted at all, which is what a new higher-priority instance
changes.

**New lemmas (part 3).** `DiscrMiss`, and `DiscrMissInst` for instances: record,
per declaration, the discrimination-tree key paths its simp and instance queries
asked about; then a theorem added under key path `k` flags only the declarations
some recorded query could match. `DiscrTree` matching is a sound pre-filter — it
may say yes where the real match fails, never no where it succeeds — so a miss
is a genuine miss. This replaces the worst rule in stage 1, "adding one
`@[simp]` lemma flags everything in scope", which is most of the repository.

### What stays approximate, and why

Listed plainly, because the design is only worth as much as this list is honest.
All of it lives in one field, `ElabReads.coarse`, and a change to anything in it
flags the declaration wholesale.

- **Tactics with their own indices.** `omega`, `decide`, `norm_num`, `grind`,
  `aesop`, `exact?` each consult environment extensions that are not
  discrimination-tree queries, or not recorded as such. Covering each means
  per-tactic instrumentation. Until then a change to one of their extensions
  flags every declaration that used that tactic — far better than everything in
  scope, far worse than exact.
- **Parsing.** `macro_rules`, `notation`, `syntax` and `set_option` act *before*
  elaboration, so they leave no trace in the info tree of the term they
  produced. A change to one must flag every declaration in its scope. This is
  the one place where the text-level fallback of §2 (context units) is still the
  right answer.
- **Reducibility and defeq.** `@[reducible]`, `@[irreducible]` and
  `set_option maxHeartbeats` change what `whnf` will unfold. Part 1 is
  conservative here: a definition's body hash is in the node, so a reader that
  could unfold it is flagged when it changes. What is not captured is a change
  to *how far* unfolding goes.
- **Simp firing on intermediate terms.** `simp` rewrites subterms it produced
  itself, so the recorded query paths must include the intermediate goals, not
  only the original. If the recording only captures the initial goal, part 3
  becomes unsound; the recording must hook the simp procedure, not the tactic
  invocation. This is the main implementation risk and it should be the first
  thing a prototype checks.
- **Elaboration order and auto-bound implicits.** Two declarations in one file
  can elaborate differently depending on order; `variable` and auto-bound
  implicits are scope, which §2 already keeps at line granularity.

### What it changes in the statements

Stage 1's `Statements.IfaceComplete` is one assumption covering the whole
dependence of a declaration on its environment, and §10 admitted it is false for
Lean. D3 splits it in three:

| | stage 1 | D3 | status |
|---|---|---|---|
| kernel | inside `IfaceComplete` | `KernelReadsExact` | exact, and provable against con-agua |
| used simp/instances | inside `IfaceComplete` | `ElabFaithful`, over `ElabReads` | assumption, but **recorded and auditable** |
| new lemma in scope | not covered at all | `DiscrMiss`, `DiscrMissInst` | **obligation on the instance**, discharged by `DiscrTree` soundness |
| parsing, other tactics | not covered at all | `ElabReads.coarse` | flagged wholesale, honestly |

The third row said "true" until the 2026-12-20 review pointed out that
`Discr.covers` is an arbitrary Boolean function in these statements, so
`DiscrMiss` is an obligation on whatever instance supplies it and not a theorem
of the file. The intent was "true of the intended instance, rather than an
assumption about the user's code" — a real distinction from `ElabFaithful`, but
not what the word "true" says.

`TrustPointSplit` is the claim that this is a refinement and not a change of
subject: `KernelReadsExact` and `ElabFaithful` together give what stage 1
assumed, so **every statement landed in change 1899 still applies and none of
them had to change.** That is only true because those statements were written
against a *parameter*, `Statements.Extractor`, rather than against the text
classifier — which is what makes D2's reversal of my stage-1 recommendation
cost nothing.

Three statements carry the payoff. `FlagSound`: under (g) and (i), a declaration
the rule leaves clean elaborates the same and gets the same kernel verdict —
`IElabSerializable` with its hypothesis discharged down to (i) alone.
`RefinesKernelFlag`: everything `Facts.Fp.Flag` reports, the D3 rule reports
too, so this cannot regress P1. `ProofOnlyClean`: a proof-only landing flags
nobody, now as a consequence of nodes rather than of a keyword list.

### Two guarantees, stated separately

The earlier version of this section argued that if `ElabFaithful` is wrong, the
kernel still runs on main, so "either it still checks — and nothing was wrong —
or it does not". **That is false and it is the same substitution this document
criticises stage 1 for.** A newly selected instance can change a definition's
value with both versions well typed. "It still kernel-checks" is strictly weaker
than "its elaboration is preserved", and a missed stale flag still matters.

So the two guarantees are separate and neither covers the other.

- **Sound stale detection**, conditional on the observation contract:
  `FlagSound`. A declaration the rule leaves clean elaborates to the same term
  *and* gets the same verdict. This is what `ElabFaithful` buys and what its
  failure costs.
- **Promotion correctness**, conditional on checking the promoted state:
  `PromotionSound`. Whatever a promoter may advance green to, the kernel accepted
  every candidate **in that very environment**. It mentions no read set, so an
  incomplete record cannot weaken it, and it forbids the real failure — promoting
  on evidence gathered in a different environment.

The earlier claim that green's independence from reads is "a structural property
with no proposition to state" was also wrong: `PromotionSound` is the
proposition. What it does **not** do is excuse a missed flag, which is why §10's
"staleness becomes advisory, green becomes the guarantee" cannot simply be
inverted either. The honest summary is that D3 makes staleness *more* precise and
leaves promotion as the independent backstop.

### What to build first

1. Record `ElabReads` for one file, from the info trees, and check the simp
   recording captures intermediate goals (the risk named above).
2. Point `Facts.Fp.Flag` at a change's read set rather than at the pinned list,
   and measure the flags on Mochi's own store against §13's arms.
3. Only then the discrimination-tree query index, which is the part that needs
   new recording rather than new use of what Lean already gives.

## 17. The 2026-12-20 specification review, and what it changed

Kiran had Codex (gpt-6-astra, high) review the statements. Verdict: revise before
implementation, with seven P1 findings and five P2s. **I agreed with all twelve.**
Four of the counterexamples I reproduced mechanically before answering and one I
proved; the full response is
`~/.cache/mochi-lead-briefs/DECL-review-response.md`.

| finding | what it was | change |
|---|---|---|
| 1 P1 | exported fingerprints used as the checked declaration's own reads | `Cand` + `Reads` separate candidates from exports; `KernelReadsExact` restated |
| 2 P1 | `ProofUnread` false — its premise let definition bodies differ | replaced by `ProofExportStable` + `ProofOnlyNoReaderFlag`, stated at the extractor |
| 3 P1 | `AgreesOn` blind to order, priority and candidate contents | `Entry.prio`; matching entries compared as **ordered lists**; queried candidates' nodes compared; new `looked` field |
| 4 P1 | no bridge from context lemmas to stored flags or a landing sequence | `EncodingFaithful`, `EngineFlagIsRule`, `ChainReachesMain` added as explicit open obligations |
| 5 P1 | green argument substituted "still builds" for "elaboration preserved" | §16 rewritten; `PromotionSound` added — the proposition I wrongly said did not exist |
| 6 P1 | `UnitStable` unsatisfiable for valid planners on duplicates | restated with a designated occurrence; `NoChurn` gains the validity premise |
| 7 P1 | `CanonicalUnique` false — tie-break read only base indices | `leLex` orders both components; `CanonicalExists` added |
| 8 P2 | `Partitioned` accepted duplicate units; branches not required clean | `LayerDistinct` added and required; `DisjointDeclsClean` requires clean branches |
| 9 P2 | `ProofOnlyClean` was context reflexivity | renamed `ObservationsReflexive`; the real claim is (h)/(h′) |
| 10 P2 | cost contract satisfiable by zero | disclosed as a placeholder; `1 +` so a no-op change is not free; C17's scanning noted |
| scope P2 | document opened with the rejected merge scope | opening rewritten to the decided scope |
| evidence P2 | 35% treated as a false-alarm rate | §1 corrected: it is a stale rate; the false-alarm share is unmeasured |

What the review did not change: the three-part shape of D3, the decision to put
the declaration layer over `Lines`, and the finding of §14 that no write-set
granularity meets the old merge criterion. What it did change is that the
statements now say what they were advertised as saying.

## 18. W-M completed: granularity is the whole measured win

The 200-landing arm, finished on a clone of the production store with no server
call. 20 of the 60 Lean landings, each with its before and after text; the 40
excluded are those writing four or more Lean files, so **the sample is biased
toward smaller changes** and n is 20. Read sets are the declarations a landing
actually *changed*, not every declaration in the files it touched.

| arm | reads keyed at | stale | read set (median) |
|---|---|---|---|
| F, all witnesses (today) | the import closure of the files written | **5/20 (25%)** | 568 paths |
| F, Lean witnesses only | the same, comparable pool | 3/20 (15%) | 568 paths |
| I | the declaration's interface | **0/20 (0%)** | **25 declarations** |
| I− | the same, with the proof body **in** the hash | **0/20 (0%)** | 25 declarations |

The refinement check (c0) holds with zero violations, as it does on all 60.

### The negative result: early cutoff bought nothing here

**Arm I and arm I− are identical, and no landing was proof-only.** I− is the
control that isolates early cutoff, so on this sample the unfoldable/proof split
— the thing §4 and §16 are largely about — contributed **nothing**. The whole
25% → 0% came from *granularity*: keying reads on declarations rather than on
paths.

Three measurements now say the same thing about Mochi's own store. Proof bodies
are 13% of declaration lines on the files more than one landing wrote (§13). No
landing in the collected set adds a `@[simp]` lemma or an instance, so D3's
discrimination-tree part is unexercised (§16). And arm I− equals arm I here.

That reorders the implementation's value *for Mochi*: slices 1–3 (the layer, the
`@iface` encoding, the flag refinement — all granularity) deliver everything
measured, while slices 5–6 (info-tree recording, discrimination-tree queries)
deliver nothing measurable on this store. Their case rests on repositories like
Kensa, which is mostly proofs over a verified x86 semantics — and I have **not**
measured Kensa's landings, only its L367/L374 conflict. Until that is measured,
"early cutoff is worth building" is a hypothesis about a repository Mochi is not.

### A measurement bug worth recording

The first run of this table reported change 1887 as proof-only. It is not: 1887
edits a **string literal** — a refusal message — inside a `def` in
`spec/Mochid.lean`. `Search.scan` replaces string contents with a space, which is
right for tokenising and wrong for an interface hash, because a string literal is
part of a definition's elaborated value. The harness now strips comments while
keeping strings (`leanparse.scan_comments_only`), and the proof-only count fell
to zero.

This is a small argument for D2 with a concrete instance behind it. A text
classifier has to be told that strings matter and comments do not; the elaborator
never faces the question, because two different string literals are two different
`Expr`s. Anything built on the classifier inherits this class of bug, which is
why it stays a measurement tool and not the shipped extractor.

## 19. W-K completed: early cutoff pays on Kensa, the simp index does not

Kiran asked for Kensa to be measured before slices 4–6 were built, because §18
found early cutoff bought nothing on Mochi's own store. It was the right call:
Kensa is a different repository and the answer splits.

Measured on a clone of the kensa store plus the forge's tree and `file-at`
endpoints — no store replay, one request at a time. The last 200 landed changes
(216–415) and the 92 `.lean` files they touched, at head.

### Reach: the opposite of what I predicted

| last 200 landings | Mochi | Kensa |
|---|---|---|
| touching ≥1 `.lean` file | 60 (30%) | **12 (6%)** |
| `.lean` files per Lean landing | median 2 | **median 16, max 35** |
| touched `.lean` files | 239 | 92 |
| of those, written by >1 landing | 27 (11%) | **50 (54%)** |

I assumed a proof-heavy repository would show *more* Lean landings. It shows
far fewer, but each is five to eight times broader, and concurrent writes to one
file are five times more common. That 54% bears on the **merge** half, which D4
moved out of scope, so it does not by itself justify slices 4–6.

### Early cutoff: 40% of hand-written Lean is proof body

Splitting generated certificates from hand-written Lean matters, and it cuts the
*opposite* way to the obvious guess — the certificates were **diluting** the
result:

| | files | declarations | proof bodies (of decl lines) | of all lines |
|---|---|---|---|---|
| `certs/` (generated) | 18 | 3,650 | 11% | 7% |
| `lean-core`, `lean-x64`, `lean-a64` (hand-written) | 70 | 3,213 | **46%** | **40%** |

So in the Lean that agents actually edit, **40% of all lines are proof bodies no
dependent can observe** — against 13% on the Mochi files more than one landing
wrote (§13). That is the early-cutoff headroom, and on Kensa it is real.

### The simp index: 29 lemmas in 3,213 declarations

| | Kensa hand-written | Mochi |
|---|---|---|
| declarations carrying a simp attribute | 29 (0.9%) | 0 |
| instances | 3 (0.1%) | 0 |

Every attribute in the whole touched set: 26 `@[simp]`, 8 `@[reducible]`, 3
`@[csimp]`, 1 `@[noinline]`, 1 `@[instance_reducible]`. Kensa proves over a
concrete machine semantics with `decide`, `omega` and its own tactics, not over a
simp set.

### What this changes about the plan

§16 ordered the work kernel reads, then info trees for simp and instances, then
discrimination-tree keys. The measurement says that middle step was designed
around the wrong thing.

- **Slice 4, kernel candidates and `ProofExportStable`: build it.** 40% of
  hand-written Kensa lines are proof bodies, so a proof-only edit flagging
  nobody is the bulk of what that repository does.
- **Slice 5, info-tree recording: build the right half.** `simpUsed` and
  `instUsed` have almost nothing to record here. What Kensa's proofs depend on
  is `looked` — ordinary constant lookups and unfoldings — and `coarse`, the
  `decide`/`omega`/custom-tactic extensions. Those are the fields worth the
  instrumentation; the simp recording is not.
- **Slice 6, the discrimination-tree query index: do not build it.** It exists to
  stop a new `@[simp]` lemma flagging everyone in scope. With 29 simp lemmas in
  3,213 declarations that problem is rare, and the index, its recording and its
  `DiscrMiss` obligation cost more than they save. `DiscrMiss` and
  `DiscrMissInst` stay as statements — they are true and cheap to keep — but
  nothing should be built against them until a repository is measured that
  actually leans on simp.

The honest summary of §18 and §19 together: **granularity is the win on Mochi,
early cutoff is the win on Kensa, and the simp machinery is the win on neither.**
