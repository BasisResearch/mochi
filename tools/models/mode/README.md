# Content and executable modes

Run `java -cp "$JAR" tlc2.TLC -config Mode.cfg Mode` in a scratch copy.
TLC 52a6ba2 checked 360 states. The initial history lengths are 0, 2259
and 1000000. A plan can lose a worker once and race one head move.
Atomic excludes a visible prefix or a commit against a stale base.
AppendBound counts objects in the current attempt. Complete requires
termination under weak fairness of Step after the bounded failures.

Run `lake env lean /path/to/Mode.lean` in a Veil package. Mode.atomic
proves the corresponding success and refusal invariants for arbitrary
edit counts. Its model has no fairness assumption or liveness theorem.
Both models abstract the existing version check and atomic publication.

In Mochi, TreeQueryLand.native_work and preview_work bound the objects, log records and
edits checked by admission. TreeQueryLand.admit_eq proves that checking
those frames against the projected preview agrees with applying the batch.
BatchGuard.guard_eq includes dirty bases and exact failure diagnostics.
The bounds exclude tree queries, history metadata scans, graph reads
and workspace materialization.
