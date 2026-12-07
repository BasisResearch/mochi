# Proof plan: graggles are exactly the lines specification

**`exec_sound` on tombstone states (2026-11-15):** proved against the new spec in `spec/Mochi/Lines/Proof/Sound.lean`. It uses no history facts, so `Hist` is unused. `step` refuses a delete of a line that isn't in the state yet and refuses a second insert of an id, and that is enough to show the final state's ids are the inserted lines, once each, flagged live iff no delete ran. The edge invariant is `[src, dst] <+ s.full` for every edge created so far, which survives inserts because the old state is a sublist of the new one.

**Spec change (2026-11-15, after prove-exists's counterexample `crossedAnchors`):** the sequential state now keeps deleted lines as tombstones (`State := List (OpId × Bool)`). An insert may be placed between context lines that are tombstones, a delete marks a line dead, and `Exec` compares live projections. With the live-list spec, `exec_exists` was false. Tombstones fix that, and the tombstone spec matches the graggle on the counterexample and on 39,000 further brute-force histories (`tools/tomb_check.py`, `tools/tomb_stress.py`). Consequences:

- `exec_sound`: the tombstone state *is* the shadow, so the invariant is "every graggle edge among inserted lines goes forward in the state".
- `exec_exists`: deletes no longer block inserts, so the constraint graph is just hb, and any hb-respecting order should run. What's left is choosing placements so the live projection is `g`.
- `exec_swap`: same idea as before, over states.

Main theorem `Mochi.Lines.graggle_iff_spec` (`spec/Mochi/Lines/Main.lean`) is proved from the lemmas in `spec/Mochi/Lines/Lemmas.lean`. The two order lemmas, `zombie_iff`, `alive_iff_live` and `exec_sound` are done. Two remain (`exec_exists`, `exec_swap`), and each has been brute-force checked on more than 6,000 forked histories (`tools/lemmas_check.py`, `tools/nd_check.py`). If a lemma turns out to be false as stated, say so with a counterexample, using the Python tools to find one. Don't weaken a lemma without telling the lead.

Rules for every proof task:

- Replace only your lemma's `sorry` in `Lemmas.lean`. Put helper lemmas in your own new file `spec/Mochi/Lines/Proof/<Topic>.lean` that imports `Mochi.Lines.Graggle`, and add one `import` line to `Lemmas.lean`.
- No `sorry`, no new `axiom`, and no `native_decide`. Check with `#print axioms`.
- Use Lean core only; there is no Mathlib. If you need a definition change in `Basic.lean` or `Graggle.lean`, keep the brute-force check passing (`tools/gen_lean_diff.py` regenerates `DiffTests.lean`) and tell the lead.
- Commit on your branch when done.

## Shared facts about `Hist` (each task may need some; prove them in your own file)

- **H1.** Ids are unique: `(ops.map (·.id)).Nodup`.
- **H2.** `past` only names earlier ops, is transitively closed, and is irreflexive. So `hb` is a strict partial order, and a schedule exists (any order compatible with the `snoc` order).
- **H3.** Context sanity: for `ins u v` by op `o`, each of `u` and `v` is a sentinel or `atom y` where `y` was inserted by an op in `o.past`, and no op in `o.past` deletes `y`. For `del x` by `o`, the insert of `x` is in `o.past`. Both follow from `ValidOn` plus `exec_sound` on the author's view. Watch out: the view's `SpecDenotes` gives `Exec` of the sub-history, and you need membership facts about that.
- **H4.** Sub-histories: for a downward-closed set `P` of ops (closed under `past`), `Hist (ops.filter (· ∈ P))`. This may be easier to avoid than to prove.

## zombie_iff, alive_iff_live (task: zombie)

Every delete of `x` saw `x`'s own insert (H3), so the edge `u → x` that the insert of `x` creates is dead as soon as any delete of `x` exists. The incoming edges of `x` are that edge plus `c → x` for every `ins _ (atom x)`. So a graggle zombie is "some delete of `x` exists, and some down-context insert into `x` was seen by no delete of `x`", which is `zombie`. With no zombie, `alive x` holds iff `x` is inserted and no delete of `x` exists, which is `Live`.

## exec_sound (task: sound): every serial result is a linear extension

**Done** in `spec/Mochi/Lines/Proof/Sound.lean`, over tombstone states (see the note at the top). The plan below was written for the old live-list spec.

Tombstone invariant. Along a schedule `l` with `d ∈ runs l []`, keep a *shadow* list of all lines inserted so far (deleted ones included) such that:

1. `d = shadow.filter (not deleted so far)`;
2. the shadow is `Nodup`;
3. every graggle edge between two shadow vertices, created by an op already run, goes forward in the shadow. Treat the sentinels as fixed first and last.

An insert of `c` placed in `d` at index `k` goes into the shadow immediately after the shadow position of `d[k-1]` (or at the front). The step function guarantees `u` is at or before `d[k-1]` and `v` is at or after `d[k]`, so the new edges `u → c → v` go forward. A delete only filters. Then `Reach` implies shadow order, which gives irreflexivity and `Pairwise ¬Reach backwards` in `d`. Membership: `d` has exactly the inserted lines with no delete run, and a full schedule runs every op. One subtlety: an edge whose target is not yet inserted can't exist, because `step` requires both anchors to be present.

## exec_swap (task: swap): adjacent incomparable lines can be swapped

Given a schedule `l` and placements producing `p ++ a :: b :: s`, with `a` and `b` reach-incomparable and no zombie, build a schedule producing `p ++ b :: a :: s`. Idea: let `y` be whichever of `a` and `b` was inserted later in `l`, and `x` the other. When `y` was inserted, its placement range was `(u_y, v_y)` in the current document. Show that `x` is strictly inside that range. If it weren't, `x` would be at or before `u_y` or at or after `v_y`, and since nothing between `x` and `y` survives to the end, there would be a reach path `x → y` or `y → x` through `u_y`/`v_y`, contradicting incomparability. Then place `y` on the other side of `x` and replay the rest of the schedule unchanged; later ops never separate them, because they end up adjacent. Making "replay unchanged" precise is the work: later inserts that land between `x` and `y` in the original must be dead by the end, and you need their placements to stay valid. A cleaner route may be to reorder the schedule so that `y`'s insert happens immediately after `x`'s, using hb-incomparability plus no zombie. Use the brute-force tools to test any intermediate claim before proving it.

## exec_exists (task: exists): a clean graggle has a serial explanation

**Status: proved** (`Proof/Exists.lean`) against the tombstone spec. Against the earlier live-list spec it was false (`crossedAnchors`). With tombstones the constraint graph below is not needed. Run the history in its own order and place each insert right after its up-context. Every step succeeds, and the only real obligation is "up-context before down-context". Restricting the current state to the author's view is a run of the view (`restrict_runs`), so by the view's uniqueness its live projection is the author's document, where the two context lines are adjacent. Then `exec_sound`, `alive_iff_live` and `eq_of_pairwise` force the result to be `g`. Brute-force checked in `tools/tomb_exists_check.py` (15,000 histories). No cleanliness is used until the last step, so every history has a serial run.

The original plan, kept for reference:

Constraint graph on ops: hb edges, plus `o → q` whenever `o` is `ins u v`, `q` is a delete of an anchor of `o` (`u` or `v`), and `q` is concurrent with `o`. In words: inserts run before concurrent deletes of their context.

1. **Acyclic when the graggle is clean.** The crossing-deletes example (`tools/conj_c.py` output) is the canonical cycle, and there the graggle has two unordered live lines.
2. **Any linearization runs.** When an insert runs, its anchors are present (no delete of them is in its past by H3, and the concurrent ones come later) and in order (by `exec_sound` on the prefix, or a direct shadow invariant). Choose each placement to agree with `g`'s order on the lines present.
3. **The result is `g`.** It is a linear extension by soundness, and a clean graggle has a unique one (`eq_of_pairwise`).

Part 1 is the heart of the proof. Check it by brute force first: compute the constraint graph in Python and assert acyclicity whenever `graggle()` is clean.

## After the five

- **Incremental graggle `apply`** (Pijul's own claim that patches commute): an explicit graph state updated op by op, with folding any hb-respecting order equal to the set-defined graggle.
- **Level D refinement:** snapshots plus graggle pushouts implement Level A's view.
