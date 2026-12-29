--------------------------- MODULE Reviews ---------------------------
EXTENDS Naturals, FiniteSets
CONSTANTS Max, Workers, Legacy
VARIABLES head, live, pending, evidence, committed, failed
vars == <<head, live, pending, evidence, committed, failed>>
\* One flagged path. Key 1 is the original; 0 is checked absence.
\* -1 is represented by Max+1 (no pending observation). A reader must
\* have seen the landing and every unseen writer before publishing.
Idle == Max+1
Current == IF live THEN head ELSE 0
Closed == IF Legacy THEN 1 \in evidence \/ (live /\ head \in evidence)
          ELSE evidence # {}
Init == /\ head = 1 /\ live = TRUE
        /\ pending = [w \in Workers |-> Idle]
        /\ evidence = {} /\ committed = {} /\ failed = {}
Read(w) == /\ w \notin failed /\ pending[w] = Idle
           /\ pending' = [pending EXCEPT ![w] = Current]
           /\ UNCHANGED <<head, live, evidence, committed, failed>>
Publish(w,seen) ==
    /\ w \notin failed /\ pending[w] # Idle
    /\ pending' = [pending EXCEPT ![w] = Idle]
    /\ evidence' = IF seen /\ (~Legacy \/ pending[w] # 0)
                   THEN evidence \cup {pending[w]} ELSE evidence
    /\ committed' = IF seen THEN committed \cup {pending[w]} ELSE committed
    /\ UNCHANGED <<head, live, failed>>
Replace == /\ head < Max /\ head' = head+1 /\ live' = TRUE
           /\ UNCHANGED <<pending, evidence, committed, failed>>
Remove == /\ live /\ live' = FALSE
          /\ UNCHANGED <<head, pending, evidence, committed, failed>>
Lose(w) == /\ w \notin failed /\ failed \cup {w} # Workers
           /\ failed' = failed \cup {w}
           /\ pending' = [pending EXCEPT ![w] = Idle]
           /\ UNCHANGED <<head, live, evidence, committed>>
Next == Replace \/ Remove \/ \E w \in Workers :
        Read(w) \/ Publish(w,TRUE) \/ Publish(w,FALSE) \/ Lose(w)
Spec == Init /\ [][Next]_vars /\
        \A w \in Workers : WF_vars(Read(w)) /\ SF_vars(Publish(w,TRUE))
Atomic == evidence = committed
Durable == committed # {} => Closed
Sound == Closed => committed # {}
Closable == ~Closed => \E w \in Workers : ENABLED Read(w) \/ ENABLED Publish(w, TRUE)
Progress == <>[]Closed
=====================================================================

