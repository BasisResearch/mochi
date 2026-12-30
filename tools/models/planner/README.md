# Mapped planner checks

Run TLC in a scratch copy of this directory. Set JAR to tla2tools.jar.
The positive cases below used TLC 52a6ba2. Replacing TRUE by FALSE
in either filename reproduces the corresponding counterexample.

```sh
java -cp "$JAR" tlc2.TLC -config PlannerTRUE.cfg Planner
java -cp "$JAR" tlc2.TLC -config SlotsTRUE.cfg Slots
java -cp "$JAR" tlc2.TLC -config Checkout.cfg Checkout
```

* Planner explores two requests, two publications and one worker loss.
  Forking while the parent forces a shared thunk leaves the child waiting
  for a vanished thread. Finish the shared boot tree and key cells before
  publication and construct each submitted text map strictly. No orphan
  and eventual completion held in 72 states.
* Slots explores six requests and capacities 1, 2, 3, 4 and 8. Separate
  the count of automated jobs from total occupancy in the same mutex.
  With four slots an ordinary plan previously blocked automation even
  with three free. Counts, opportunity and completion held in 5,080
  states. Occupancy.take_ok in Mochid.lean checks the admission bound
  and matching release. Nonblocking reservations model successful takes.
* Checkout explores a generation change, an ownership claim and loss
  during planning. Only a finished result from the current generation
  can be reused after the writer checks ownership. Otherwise the writer
  refuses or recomputes under the original rules. The model treats
  recomputation and dispatch as one writer step. No stale acceptance,
  one audit on success and completion held in 84 states.

Liveness assumes weak fairness, finite arrivals and at most one worker
loss per run. These checks do not cover process failure during a durable
write or starvation under unbounded arrivals. The models abstract
request contents and assume the existing writer serializes publication.

Planner.lean proves the orphan invariant by induction on reachability
for any generation bound. Check it with `lake env lean /path/to/Planner.lean`
from a scratch package with Veil c9e0439e03bba55397980be338b44bcf860fc591.
The model abstracts the Lean runtime's fork behavior.
