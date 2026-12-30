---------------------------- MODULE Handoff ----------------------------
EXTENDS Naturals, FiniteSets, Sequences
CONSTANTS Requests, Capacity
VARIABLES phase, seen, queue, old, fresh, doneOld, doneNew
v == <<phase, seen, queue, old, fresh, doneOld, doneNew>>
Init == /\ phase = "old" /\ seen = {} /\ queue = <<>>
        /\ old = {} /\ fresh = {} /\ doneOld = {} /\ doneNew = {}
Arrive(r) ==
  /\ r \in Requests \ seen /\ Len(queue) < Capacity
  /\ seen' = seen \cup {r} /\ queue' = Append(queue,r)
  /\ UNCHANGED <<phase,old,fresh,doneOld,doneNew>>
Take ==
  /\ Len(queue) > 0 /\ phase \in {"old","new"}
  /\ queue' = Tail(queue)
  /\ old' = IF phase = "old" THEN old \cup {Head(queue)} ELSE old
  /\ fresh' = IF phase = "new" THEN fresh \cup {Head(queue)} ELSE fresh
  /\ UNCHANGED <<phase,seen,doneOld,doneNew>>
Reply(r) ==
  /\ r \in old \cup fresh
  /\ old' = old \ {r} /\ fresh' = fresh \ {r}
  /\ doneOld' = doneOld \cup ({r} \cap old)
  /\ doneNew' = doneNew \cup ({r} \cap fresh)
  /\ UNCHANGED <<phase,seen,queue>>
Release ==
  /\ \/ phase = "old" /\ phase' = "drain"
     \/ phase = "drain" /\ old = {} /\ phase' = "copy"
     \/ phase = "copy" /\ phase' = "boot"
     \/ phase = "boot" /\ phase' \in {"new","rollback"}
     \/ phase = "rollback" /\ phase' = "new"
  /\ UNCHANGED <<seen,queue,old,fresh,doneOld,doneNew>>
Next == Release \/ Take \/ (\E r \in Requests : Arrive(r) \/ Reply(r))
        \/ (phase = "new" /\ seen = doneOld \cup doneNew /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Release) /\ WF_v(Take)
        /\ (\A r \in Requests : WF_v(Reply(r)))
Queued == {queue[i] : i \in DOMAIN queue}
Conserved == /\ seen = Queued \cup old \cup fresh \cup doneOld \cup doneNew
             /\ Cardinality(seen) = Len(queue) + Cardinality(old) +
                 Cardinality(fresh) + Cardinality(doneOld) + Cardinality(doneNew)
Exclusive == /\ doneOld \cap doneNew = {}
             /\ (old # {} => phase \in {"old","drain"})
             /\ (fresh # {} => phase = "new")
Drains == <>[](phase = "new" /\ old = {})
Progress == \A r \in Requests : (r \in seen) ~> (r \in doneOld \cup doneNew)
========================================================================
