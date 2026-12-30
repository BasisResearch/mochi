---------------------------- MODULE Handoff ----------------------------
EXTENDS Dispatch
\* A compiler command must return before Lake can write its trace.
VARIABLE returned
state == <<vars, returned>>
Begin == Init /\ returned = {}
Return(k,w) ==
    /\ owner[k] = w \/ <<k,w>> \in revoked
    /\ <<k,w>> \notin returned
    /\ returned' = returned \cup {<<k,w>>}
    /\ UNCHANGED vars
Trace(k,w) == <<k,w>> \in returned /\ Upload(k,w)
Move == /\ ~Finished
        /\ \/ Exhausted /\ UNCHANGED returned
           \/ \E k \in Keys, w \in Workers :
              \/ Return(k,w)
              \/ /\ UNCHANGED returned
                 /\ \/ Assign(k,w)
                    \/ Lose(k,w) /\ <<k,w>> \notin returned
                    \/ Trace(k,w)
                    \/ Publish(k,w)
Run == Begin /\ [][Move \/ (Finished /\ UNCHANGED state)]_state /\ WF_state(Move)
TraceAfterReturn == staged \subseteq returned
=======================================================================
