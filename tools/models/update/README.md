# Bounded release checks

Two invocations observe builds 1 through 3. Build 3 requires protocol 2.
The model treats acquisition, verification, publication and dispatch as
separate steps. The lock owner can disappear at any point. An interrupted
download leaves no verified object. The next owner may retry. A successful
transfer supplies both callers.

Run from this directory with a user-local JRE and TLC jar.

```sh
java -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config Update.cfg Update.tla
for check in Guard Deadline; do
  sed "s/$check = TRUE/$check = FALSE/" Update.cfg >"/tmp/$check.cfg"
  java -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config "/tmp/$check.cfg" Update.tla
done
```

TLC explored 992 distinct states (2,907 generated, depth 13). It found no
deadlock or violation of exclusive ownership, verified publication, one
verified transfer per build, monotonic installation, dispatch floor or
deadline. Disabling Guard violates ProtocolFloor. Disabling Deadline
violates Bounded. Time can advance with a permanently blocked worker.
Progress needs only weak fairness of the clock.

Use the [scratch Veil dependency](../conflicts/README.md) with
`lake build Mochi.Shell.Upgrade` in spec. Run its final Lean command with
`tools/models/update/Update.lean` in place of the conflict model.
`Update.noRollback` and `Update.boundedDispatch` use the executable
`canPublish` and `mayDispatch` guards for arbitrary natural numbers.
The waiting invariant is strict. Each clock tick consumes one unit of
budget and the last tick stops the worker even without a reply. A running
command has a known protocol floor and a compatible image.

The floor is the published protocol observed for this invocation. An
independent server can advance after observation. Wire requests still
undergo protocol checking. The model assumes a trusted release origin,
monotone protocol publication, flock exclusion, atomic rename and OS
release on death. A cache entry models the same verified generation and
basis across participants. Corruption or eviction can require a refetch.
The real watchdog uses CLOCK_MONOTONIC and polls every 10 ms. Scheduling,
local OS calls and error reporting can add latency. This proves a bound
on update waiting, not a real-time guarantee on a suspended machine or
a bound on the requested command.

The launcher regression uses a five-second budget and a blocked transfer,
unavailable or incompatible releases, bad hashes, three concurrent commands
across both managed slots and a real multi-page update on Linux.
