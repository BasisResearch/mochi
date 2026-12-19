# The per-declaration redesign: interface-hash read sets

Board item `K-decl-read-write-sets` (Kensa's request 4, filed as change 1884).
Done-when: replaying Kensa's L367/L374 gives fewer file conflicts than today's
three (x64 `Isa.lean`, `BufSeg.lean`, `Prod.lean`).

This is **stage 1: the design and the theorem statements only.** Nothing on the
landing path changes, and no existing statement changes. The statements are in
`spec/Mochi/Decl/Statements.lean`, each as a `def NAME : Prop`, type-checked
with no `sorry`. The open choices for Kiran are in §9.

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
   proof-irrelevant. This is the single largest source of false alarms in a
   proof repository, where most landings are proof edits.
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
text (§4). Statement (f3) says this in the form that can fail: for *any*
validated plan, the declaration write set computed from the emitted operations
is the set of units whose text changed. So Mochi's per-declaration staleness
stops being a function of `lcsPairs`.

For blame *inside* a unit, which still needs line identity, statement (f2) pins
a canonical planner: among the longest valid alignments, the lexicographically
least in base indices. On `[A₇,A₈] → [A]` that is `[(0,0)]`, which keeps line 7
and deletes line 8 — a choice, but now a *specified* one, and (f2') says any
two planners meeting the condition agree, so blame is reproducible by anyone
(G7).

**`churn` (a valid empty plan churns an unchanged line).** Statement (f1)
lifts `keepUnchanged`/`guarded` to declarations: under a canonical planner, a
unit whose text is unchanged keeps every line id and emits no operation that
touches it — hence no interface write, hence no dependent flagged. Note the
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

### Read sets: prediction 2, as first written, is false

The repository has 26,266 distinct qualified declaration names. Resolving each
declaration's tokens by Mochi's own rule (`Search.Decl.scopes`):

| quantity | median | mean | p90 | max |
|---|---|---|---|---|
| declarations named by **one** declaration (arm I, one-declaration change) | 5 | 6.6 | 13 | 112 |
| dependents of **one** declaration (the other term of bound (e)) | 1 | 6.6 | 8 | 3,731 |
| import closure of a `.lean` file a landing wrote (arm F) | 612 | 565 | — | 981 |
| arm I summed over **every** declaration in the files a landing wrote | 224 | 332 | — | 1,086 |

Read the last two rows together. For a change that touches **one**
declaration, the read set falls from about 612 paths to about 5 declarations —
two orders of magnitude, which is the case §8 was written for. But Mochi's
landings rewrite whole files (median 2 `.lean` files each), and the union over
every declaration in those files is 224 keys: still smaller than 612, but only
by 2.7×, and for the four largest landings arm I is **larger** than arm F
(L1845: 1,086 declaration keys against 981 paths).

So the honest statement is the conditional one: **declaration granularity does
not shrink a read set by itself.** A path holds about 11 declarations, so
keying finer multiplies the count unless the change touches few of them. The
reduction comes from two other places — the change being declaration-scoped,
and early cutoff removing proof-only writes — and not from granularity. §8 as
first written overstated this; the cost bound (e) is the statement that
survives, because it is about the touched declarations and their dependents
rather than about read-set size. The dependents term is heavy-tailed: median 1
and 18% of declarations have none, but `Mochi.Impl.R` has 3,731, so a change to
a core type is expensive under any granularity.

A live example arrived while this was being written. Landing 1899 — the change
that added this document and `spec/Mochi/Decl/Statements.lean`, six files —
reported: `build graph: 971 imported file(s) added to the read set`.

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

