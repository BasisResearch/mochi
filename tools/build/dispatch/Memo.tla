------------------------------ MODULE Memo ------------------------------
EXTENDS Naturals
\* Two user actions want different verified inputs. Slot is the last entry
\* of a bounded memo. A reference taken under lock survives replacement.
Needs == <<2,2,3>>
A == DOMAIN Needs
VARIABLES slot, held, done, lost
vars == <<slot, held, done, lost>>
Init == /\ slot = 0 /\ held = [a \in A |-> 0] /\ done = {} /\ lost = {}
Ready == A \ (done \cup lost)
Lookup(a) ==
  /\ held[a] = 0
  /\ held' = [held EXCEPT ![a] = IF slot = Needs[a] THEN slot ELSE 1]
  /\ UNCHANGED <<slot,done,lost>>
\* 1 is a private incomplete fill. No lock is held while it runs.
Verify(a) ==
  /\ held[a] = 1
  /\ held' = [held EXCEPT ![a] = Needs[a]]
  /\ slot' = Needs[a]
  /\ UNCHANGED <<done,lost>>
Use(a) ==
  /\ held[a] > 1
  /\ done' = done \cup {a}
  /\ UNCHANGED <<slot,held,lost>>
Lose(a) ==
  /\ lost' = lost \cup {a}
  /\ UNCHANGED <<slot,held,done>>
Step == \E a \in Ready : Lookup(a) \/ Verify(a) \/ Use(a) \/ Lose(a)
Next == Step \/ (Ready = {} /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)
Verified == /\ slot \in {0} \cup {Needs[a] : a \in A}
            /\ \A a \in A : held[a] \in {0,1,Needs[a]}
            /\ \A a \in done : held[a] = Needs[a]
Progress == <>(Ready = {})
=============================================================================

