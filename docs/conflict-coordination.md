# Conflict coordination

Start with the landing ID in the report. Keep one workspace per worker.
A claim is cooperative ownership under the store's existing access controls.
The generation number fences retries. Anyone sharing a workspace also shares its authority.

```sh
mochi conflict claim L5 --workspace Regex --ttl 300 --json
mochi conflict status L5 --workspace Phone --json
mochi conflict wait L5 --workspace Phone --timeout 30 --json
mochi conflict renew L5 --workspace Regex --ttl 300 --json
mochi conflict release L5 --workspace Regex --json
```

All commands support local stores and the usual explicit or remembered remote.
The server expands the IDs through open landing and file links. A refreshed
base must decide all its open file and tree conflicts together. Stale-only
landings remain independent. One request acquires the entire expanded set
or none of it. Use the returned IDs when integrating, testing and resolving.
Keep the checked-refresh and verification steps in the [agent workflow](agent-workflow.md).
Release the claim before handing off unfinished work.

* The workspace holds the claim until the server deadline. TTL defaults to
  300 seconds and must be between 1 and 3600. Repeat claim after a lost reply.
  This recovers a live generation without extending its deadline.
* Renew with the full set if a lease spans independent groups. Recheck status
  after a group grows. A sole owner can recover the expanded claim. Once two
  leases overlap a newly connected group, neither can be extended over it.
  Either owner can release its own lease. Otherwise wait for expiry.
* Status returns the owner and deadline when leased. Wait samples status
  without holding the store lock between polls. It stops on resolution,
  availability, failure or the caller's timeout. Timeout does not transfer
  ownership. Claim again before starting work. A stale token cannot resolve.
* Exit 6 covers contention, expired claims and timeout. Inspect `status`.
  A contended peer can do other work. [The agent hooks](agent-skill.md)
  notify workers of changes at tool boundaries. They never edit files.
* Legacy protocol 4 resolvers can still resolve an unclaimed group.
  Live claims are enforced at the updated writer even for old clients.
  A coordination request uses a reserved invalid conflict ID and empty
  workspace input. Older servers cannot grant it. Check client and server
  support before relying on coordination. Keep one designated resolver on
  older installations.

## Concurrent resolution

A repeated resolve for known closed IDs returns `already_resolved`. Inspect
`resolutions` per ID, `resolved_by` for the latest identified resolver,
`original_changes`, `remaining` and `reconciliation`. Mixed requests report
still-open work without changing it. Genuinely unknown IDs fail with exit 1.
A replay never appends a change, acknowledges a workspace or overwrites
local edits. After losing a reply, inspect workspace status before refresh.

The writer checks the submitting workspace's recorded edits against current
head. A user-supplied agent label alone cannot establish authorship.
An exact match or an unambiguous surviving edit can be `preserved`.
A demonstrably absent edit is `missing`. Ambiguous context, unsupported
history, dropped proofs and incomplete provenance require review. Inspect
the per-path delta and recover missing changes separately. Exit 5 means
verification is incomplete or obligations remain. Exit 0 on a closed retry
requires a known resolver, evidence for every closed ID, no remaining work
and a nonempty set of entirely preserved rows. Rerun the task's checks on
head. The report does not certify semantic equivalence or unlanded edits.

## Safety and progress

The writer checks ownership at the serialized decision point. The ordinary
resolver still enforces the landing rules. `Coord.exclusive` proves two
admissions touching a live claim must agree on owner and generation.
`Claims.expand_closed` and `joint_covered` establish coverage.
`success_requires_origins` and `success_requires_evidence` constrain green
replies. See [trusted assumptions](TCB.md).

`Mochi/Coord/Liveness.lean` models a fixed, open, connected component
over writer steps. Releases and unrelated changes cannot extend its latest
deadline. `grant_step` relates claims and full-lease renewals to the guard.
`blocked_step` prevents extension while multiple holders obstruct admission.
With an advancing clock, `recurrent` proves that every suffix contains a
turn with at most one holder. The proof allows repeated renewal attempts.
With a finite roster and strong fairness for eligible resolvers submitting
current credentials, `eventual_admission` proves passage through the lease
gate. `eventual_grant` gives an individual retrying worker a fresh generation
once competing extensions cease and time advances monotonically.

These results concern admission. They assume valid requests, consistent
snapshots and a functioning writer. A voluntary batch of independent groups
can face continuing unrelated renewals. A paused clock, unfair scheduling,
network loss, continual head changes and failing verification can prevent
completion. The command timeout bounds polling independently of the proof.

## Reproduction

Use throwaway stores. Build both clients and daemons from the same toolchain.
Set `BEFORE` and `BEFORED` to the executables from revision 1995. Set
`ARCHIVE` to the W1-s00 2C store directory containing `.mochi`.
The archived store must match all three checksums in the incident test.

```sh
(cd spec && lake build mochi mochid && lake env lean --run ../tools/coord_claims_check.lean)
(cd spec && lake env lean Mochi/Coord/ReconcileTests.lean && lake env lean Mochi/Coord/ResolutionTests.lean)
python3 -B tools/coordination_test.py --before "$BEFORE" --before-daemon "$BEFORED"
python3 -B tools/coordination_test.py --before "$BEFORE" --before-daemon "$BEFORED" --lanes local mapped --pairs 7
python3 -B tools/coord_incident_test.py "$ARCHIVE" --before "$BEFORE"
python3 -B tools/agent/eval/replay_glm2c.py
python3 -B tools/agent/eval/conflict_hooks.py 7
```

The five routes exercise local loaded and mapped stores, one-shot HTTP,
and loaded and mapped daemons. They cover restart, competing claims,
growth, release, expiry, fencing, concurrent resolve, lost acknowledgement,
head drift, a stalled endpoint and preservation of private work.
See [the measured pilot](agent-skill.md) for tokens, worker time and
the limitations of counterfactual replay.

## Paired results on the MBP

Seven alternating pairs used the 1995 control and this change, built
with the same toolchain. Times are medians in milliseconds. The synthetic
three-file case used new private stores and localhost for HTTP. Other
verification ran on the same machine. See [raw timing samples](../tools/agent/eval/coordination-ms.json).

| Route and operation | 1995 | Coordinated |
| --- | ---: | ---: |
| Local flagged land | 30.00 | 30.01 |
| Local first resolve | 29.89 | 33.01 |
| Local retry | 21.75 | 21.28 |
| Local follow-up list | 17.67 | omitted |
| Mapped daemon flagged land | 91.01 | 87.91 |
| Mapped daemon first resolve | 120.93 | 90.88 |
| Mapped daemon retry | 104.95 | 106.45 |
| Mapped daemon follow-up list | 29.77 | omitted |

On the archived 1990 store, the 1995 retry failed in 87.73 ms and a
separate list took 80.20 ms. Median paired total was 168.64 ms.
The updated retry took 52.17 ms. A separate status probe took 47.41 ms.
The replay reconstructed Regex at change 5 with a private unlanded edit.
The reply identified change 7 for F467, F2004 and F4006, no open IDs
and uncertain preservation. Exit 5 required review. The store and
workspace were unchanged. A few local operations cost more. These
samples measure CLI latency, excluding model inference and integration.
