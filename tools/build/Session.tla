--------------------------- MODULE Session ---------------------------
EXTENDS Naturals, FiniteSets
\* One immutable build generation. A new input map starts a new generation.
\* Two independent jobs may complete in either order before the join.
K == {1,2,3}
W == {1,2}
Deps(k) == IF k = 3 THEN {1,2} ELSE {}
None == 0
VARIABLES live, active, owner, returned, traced, replied, visible, installed,
          pending, closed
vars == <<live, active, owner, returned, traced, replied, visible, installed,
          pending, closed>>
Init ==
    /\ live = W /\ active = {}
    /\ owner = [k \in K |-> None]
    /\ returned = {} /\ traced = {} /\ replied = {}
    /\ visible = {}
    /\ installed = [w \in W |-> {}]
    /\ pending = {} /\ closed = FALSE
Committed == {p[1] : p \in visible}
Pair(k) == <<k,owner[k]>>
Start(k,w) ==
    /\ w \in live /\ k \notin active \cup Committed
    /\ Deps(k) \subseteq Committed
    /\ active' = active \cup {k}
    /\ owner' = [owner EXCEPT ![k] = w]
    \* Install previously missing imports before feeding the target.
    /\ installed' = [installed EXCEPT ![w] = @ \cup Deps(k)]
    /\ UNCHANGED <<live, returned, traced, replied, visible, pending, closed>>
Compile(k) ==
    /\ k \in active /\ Pair(k) \notin returned
    /\ returned' = returned \cup {Pair(k)}
    /\ UNCHANGED <<live, active, owner, traced, replied, visible, installed, pending, closed>>
Trace(k) ==
    /\ k \in active /\ Pair(k) \in returned \ traced
    /\ traced' = traced \cup {Pair(k)}
    /\ UNCHANGED <<live, active, owner, returned, replied, visible, installed, pending, closed>>
Reply(k) ==
    /\ k \in active /\ Pair(k) \in traced \ replied
    /\ replied' = replied \cup {Pair(k)}
    /\ UNCHANGED <<live, active, owner, returned, traced, visible, installed, pending, closed>>
Publish(k) ==
    /\ k \in active /\ Pair(k) \in replied
    /\ active' = active \ {k}
    /\ visible' = visible \cup {<<k, k>>}
    /\ UNCHANGED <<live, owner, returned, traced, replied, installed, pending, closed>>
Lose(w) ==
    /\ w \in live /\ Cardinality(live) > 1
    /\ live' = live \ {w}
    /\ LET lost == {k \in active : owner[k] = w}
       IN /\ active' = active \ lost
          /\ pending' = pending \cup {Pair(k) : k \in lost}
    /\ UNCHANGED <<owner, returned, traced, replied, visible, installed, closed>>
Discard(p) ==
    /\ p \in pending /\ pending' = pending \ {p}
    /\ UNCHANGED <<live, active, owner, returned, traced, replied, visible, installed, closed>>
Drain ==
    /\ Committed = K /\ pending = {} /\ closed' = TRUE
    /\ UNCHANGED <<live, active, owner, returned, traced, replied, visible, installed, pending>>
Next ==
    /\ ~closed
    /\ \/ \E k \in K :
             \/ \E w \in W : Start(k,w)
             \/ Compile(k) \/ Trace(k) \/ Reply(k) \/ Publish(k)
       \/ \E w \in W : Lose(w)
       \/ \E p \in pending : Discard(p)
       \/ Drain
Step == Next \/ (closed /\ UNCHANGED vars)
Spec == Init /\ [][Step]_vars /\ WF_vars(Next)
KeySound == \A p \in visible : p[2] = p[1] /\ Pair(p[1]) \in replied
Complete == replied \subseteq traced /\ traced \subseteq returned
InputsReady == \A k \in active :
    owner[k] \in live /\ Deps(k) \subseteq installed[owner[k]]
NoStale == \A p \in pending : p[2] \notin live
NoLostUpdate == [][visible \subseteq visible']_vars
NoStarvation == \A k \in K : (Deps(k) \subseteq Committed) ~> (k \in Committed)
Closes == <>closed
====================================================================
