# Build store proof architecture

## Obligations

Publication introduces a result. GC removes results. Pin, aborted upload,
disk damage and local installation change availability. The held-out case
is a hit through a second machine. The required observation is equality to
execution of the same key. Directory structure and worker count do not occur
in that observation.

Both blind proposals chose one trusted relation from action keys to committed
digests and a separate check of untrusted bytes. One described the relation
as a join, the other as a cut. These are the same proof. The alternative,
requiring every stored byte to be correct at every step, fails on a damaged
local copy before any read. The checked reader still works on this case.
Removing the verification permits a corrupt local copy to hide a good shared
copy. Test this by corrupting the local payload and checking the returned bytes.

## Pilot

[Build systems à la carte](https://doi.org/10.1145/3236774), ICFP 2018,
PDF pp. 15–16, separates constructive traces from scheduling. Store the
result together with the dependency evidence. [Replicated data types](https://doi.org/10.1145/2535838.2535848),
POPL 2014, PDF p. 4, distinguishes visibility from arbitration. Here one
SQLite commit determines visibility. No replica arbitrates conflicting builds.

[Differential restriction categories](https://tac.mta.ca/tac/volumes/25/21/25-21abs.html),
definition 2.13, p. 545, gives the join of compatible partial maps. The objects
here are keys, committed digests and output bundles. Compose the partial index
with checked readers from digests to bundles. If both readers accept, integrity
gives equal results. Their domains can be united. Arbitrary raw byte maps fail
compatibility. The Lean proof uses Option and a filtration check directly.

In spec/Mochi/BuildCache/Sound.lean, provenance is the induction. The public
key_sound theorem consumes that fact once. The second layer adds one case
split and no new step rules. In tools/build/proof/Protocol.lean, Veil
reachability refines the same relation through commit or restriction.
The held-out invariant_hits theorem is one application of key_sound.
Checked with propext and Quot.sound. No pre-existing theorem was edited.
This proves a model. It assumes collision-free accepted digests and a trusted,
deterministic producer. It does not prove that arbitrary Lake programs read
only their declared inputs, nor that the Python transaction implements Lean.
