--------------------------- MODULE Dispatch ---------------------------
EXTENDS Naturals, FiniteSets
CONSTANTS Workers, Reliable
ASSUME Reliable \subseteq Workers /\ 0 \notin Workers
Keys == 1..4
Deps(k) == CASE k=1 -> {} [] k=4 -> {2,3} [] OTHER -> {1}
VARIABLES owner, revoked, staged, visible, failed
vars == <<owner, revoked, staged, visible, failed>>
Done == {k \in Keys : visible[k] # 0}
Active == {k \in Keys : owner[k] # 0}
Finished == failed \/ Done = Keys
Init == /\ owner = [k \in Keys |-> 0]
        /\ revoked = {} /\ staged = {} /\ visible = owner /\ failed = FALSE
Can(k,w) == /\ k \notin Done \cup Active /\ Deps(k) \subseteq Done
            /\ <<k,w>> \notin revoked
            /\ \A j \in Active : owner[j] # w
Assign(k,w) == /\ Can(k,w)
               /\ owner' = [owner EXCEPT ![k] = w]
               /\ UNCHANGED <<revoked, staged, visible, failed>>
\* A detached attempt can finish uploading even after its lease is revoked.
Upload(k,w) == /\ owner[k]=w \/ <<k,w>> \in revoked
               /\ <<k,w>> \notin staged
               /\ staged' = staged \cup {<<k,w>>}
               /\ UNCHANGED <<owner, revoked, visible, failed>>
Lose(k,w) == /\ owner[k]=w /\ w \notin Reliable
             /\ owner' = [owner EXCEPT ![k] = 0]
             /\ revoked' = revoked \cup {<<k,w>>}
             /\ UNCHANGED <<staged, visible, failed>>
Publish(k,w) == /\ <<k,w>> \in staged /\ owner[k]=w
                /\ visible' = [visible EXCEPT ![k] = w]
                /\ owner' = [owner EXCEPT ![k] = 0]
                /\ UNCHANGED <<revoked, staged, failed>>
Exhausted == /\ Active = {} /\ ~(\E k \in Keys, w \in Workers : Can(k,w))
             /\ failed' = TRUE /\ UNCHANGED <<owner, revoked, staged, visible>>
Advance == /\ ~Finished
           /\ Exhausted \/ \E k \in Keys, w \in Workers :
                Assign(k,w) \/ Upload(k,w) \/ Lose(k,w) \/ Publish(k,w)
Next == Advance \/ (Finished /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Advance)
Exclusive == /\ Done \cap Active = {}
             /\ \A k,j \in Active : k # j => owner[k] # owner[j]
Closed == \A k \in Done \cup Active : Deps(k) \subseteq Done
Complete == \A k \in Done : <<k,visible[k]>> \in staged \ revoked
NoLostUpdate == [][\A k \in Done : visible'[k] = visible[k]]_vars
Progress == <>Finished
NoStarvation == \A k \in Keys : (Deps(k) \subseteq Done) ~> (k \in Done \/ failed)
Survival == Reliable # {} => <>(Done = Keys)
=======================================================================
