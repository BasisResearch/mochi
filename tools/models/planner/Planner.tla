--------------------------- MODULE Planner ---------------------------
EXTENDS Naturals, TLC
CONSTANT Eager
VARIABLES gen, root, slot, lost, todo
vars == <<gen,root,slot,lost,todo>>
Init == /\ gen = 0 /\ root = "lazy" /\ slot = "free"
        /\ lost = FALSE /\ todo = 2
Force == /\ root = "lazy" /\ root' = "forcing"
         /\ UNCHANGED <<gen,slot,lost,todo>>
Finish == /\ root = "forcing" /\ root' = "ready"
          /\ UNCHANGED <<gen,slot,lost,todo>>
Publish == /\ gen < 2 /\ root = "ready" /\ gen' = gen+1 /\ root' = "lazy"
           /\ UNCHANGED <<slot,lost,todo>>
Fork == /\ slot = "free" /\ todo > 0 /\ (~Eager \/ root = "ready")
        /\ slot' = IF root = "forcing" THEN "orphan" ELSE "working"
        /\ UNCHANGED <<gen,root,lost,todo>>
Return == /\ slot = "working" /\ slot' = "free" /\ todo' = todo-1
          /\ UNCHANGED <<gen,root,lost>>
Lose == /\ slot # "free" /\ ~lost /\ lost' = TRUE /\ slot' = "free"
        /\ UNCHANGED <<gen,root,todo>>
Done == /\ todo = 0 /\ UNCHANGED vars
Work == Force \/ Finish \/ Fork \/ Return
Next == Work \/ Lose \/ Publish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)
NoOrphan == slot # "orphan"
Completes == <>(todo = 0 /\ slot = "free")
=====================================================================
