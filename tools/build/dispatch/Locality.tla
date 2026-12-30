---------------------------- MODULE Locality ----------------------------
EXTENDS Handoff
\* One slot per device. A cheap busy producer may beat an idle consumer.
\* Cost estimates influence assignment only. Any active attempt may
\* finish or be lost independently, including while the queue waits.
Candidate(k,w) ==
    /\ k \notin Done \cup Active /\ Deps(k) \subseteq Done
    /\ <<k,w>> \notin revoked
Missing(k,w) == {d \in Deps(k) : visible[d] # w}
Cost(k,w) == 2 * Cardinality(Missing(k,w)) +
             (IF \E j \in Active : owner[j] = w THEN 1 ELSE 0)
Best(k,w) == \A v \in Workers : Candidate(k,v) => Cost(k,w) <= Cost(k,v)
LocalMove == /\ Move
             /\ \A k \in Keys : owner[k] = 0 /\ owner'[k] # 0 => Best(k,owner'[k])
LocalRun == Begin /\ [][LocalMove \/ (Finished /\ UNCHANGED state)]_state /\ WF_state(LocalMove)
==========================================================================
