----------------------- MODULE Join -----------------------
EXTENDS Naturals
VARIABLES a,b,j,phase,version,saved,lost
vars == <<a,b,j,phase,version,saved,lost>>
Values == {0,1,2,3}
(* 0 is stock, 1 and 2 are distinct candidate nodes, 3 absent. *)
Approved(x) == x = 1
Imported(p,q) == j = p \/ (j = q /\ Approved(q))
Valid == Imported(a,b) /\ Imported(b,a) /\ j # 3
Init == /\ a \in Values /\ b \in Values /\ j \in Values
        /\ phase = "check" /\ version = 0 /\ saved = 0 /\ lost = FALSE
Check == /\ phase = "check" /\ saved' = version
         /\ phase' = IF Valid THEN "ready" ELSE "reject"
         /\ UNCHANGED <<a,b,j,version,lost>>
Loss == /\ phase = "ready" /\ ~lost /\ lost' = TRUE /\ phase' = "check"
        /\ UNCHANGED <<a,b,j,version,saved>>
Move == /\ phase = "ready" /\ version = 0 /\ version' = 1
        /\ b' \in Values /\ UNCHANGED <<a,j,lost,saved,phase>>
Commit == /\ phase = "ready" /\ phase' = IF saved = version THEN "done" ELSE "reject"
          /\ UNCHANGED <<a,b,j,version,saved,lost>>
End == phase \in {"done","reject"} /\ UNCHANGED vars
Step == Check \/ Commit
Next == Step \/ Loss \/ Move \/ End
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)
Sound == phase = "done" => /\ saved = version /\ j # 3
                            /\ ((a = j /\ b = j) \/ (Approved(j) /\ j \in {a,b}))
Terminates == <> (phase \in {"done","reject"})
=========================================================
