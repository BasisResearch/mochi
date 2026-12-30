--------------------------- MODULE Store ---------------------------
EXTENDS FiniteSets
W == {1,2}
K == {"a","b"}
Idle == <<"idle","idle">>
VARIABLES stage, committed, pins, observed
vars == <<stage, committed, pins, observed>>
Init == /\ stage = [w \in W |-> Idle]
        /\ committed = {}
        /\ pins = [w \in W |-> {}]
        /\ observed = {}
Start(w,k) ==
    /\ stage[w] = Idle
    /\ stage' = [stage EXCEPT ![w] = <<k,"partial">>]
    /\ UNCHANGED <<committed,pins,observed>>
Transfer(w) ==
    /\ stage[w][2] = "partial"
    /\ \E bytes \in K \cup {"corrupt"} :
          stage' = [stage EXCEPT ![w][2] = bytes]
    /\ UNCHANGED <<committed,pins,observed>>
Finish(w) ==
    /\ stage[w] # Idle
    /\ stage' = [stage EXCEPT ![w] = Idle]
    /\ LET k == stage[w][1] IN
       \/ /\ stage[w][2] = k
          /\ committed' = committed \cup {stage[w]}
          /\ pins' = [pins EXCEPT ![w] = @ \cup {k}]
       \/ UNCHANGED <<committed,pins>>  \* loss or invalid bytes
    /\ UNCHANGED observed
Reserve(w,want) ==
    LET found == {p \in committed : p[1] \in want}
        held == {p[1] : p \in found}
    IN /\ pins' = [pins EXCEPT ![w] = @ \cup held]
       /\ observed' = observed \cup found
       /\ UNCHANGED <<stage,committed>>
Drop(w,keep) ==
    /\ pins' = [pins EXCEPT ![w] = @ \cap keep]
    /\ UNCHANGED <<stage,committed,observed>>
Release(w) == \E keep \in SUBSET K : Drop(w,keep)
Live == UNION {pins[w] : w \in W}
Garbage == {p \in committed : p[1] \notin Live}
GC == /\ Garbage # {}
      /\ committed' = committed \ Garbage
      /\ UNCHANGED <<stage,pins,observed>>
Next == GC \/ \E w \in W :
    Transfer(w) \/ Finish(w) \/ Release(w) \/
    (\E k \in K : Start(w,k)) \/ (\E want \in SUBSET K : Reserve(w,want))
Spec == Init /\ [][Next]_vars /\ WF_vars(GC) /\ (\A w \in W : WF_vars(Finish(w)))
KeySound == \A p \in committed \cup observed : p[1] = p[2] /\ p[1] \in K
NoLostPin == \A k \in Live : <<k,k>> \in committed
NoStarvation == \A w \in W : stage[w] # Idle ~> stage[w] = Idle
Collect == \A k \in K : <<k,k>> \in Garbage ~> <<k,k>> \notin Garbage
===================================================================
