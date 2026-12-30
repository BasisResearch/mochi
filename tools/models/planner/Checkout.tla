--------------------------- MODULE Checkout -------------------------------
EXTENDS Naturals
VARIABLES gen, holder, stage, plan, accepted, lost, events
vars == <<gen,holder,stage,plan,accepted,lost,events>>
Init == /\ gen = 0 /\ holder = FALSE /\ stage = "start" /\ plan = 0
        /\ accepted = FALSE /\ lost = FALSE /\ events = 0
Start == /\ stage = "start" /\ stage' = "planning" /\ plan' = gen
         /\ UNCHANGED <<gen,holder,accepted,lost,events>>
Ready == /\ stage = "planning" /\ stage' = "ready"
         /\ UNCHANGED <<gen,holder,plan,accepted,lost,events>>
Crash == /\ stage = "planning" /\ ~lost /\ lost' = TRUE /\ stage' = "start"
         /\ UNCHANGED <<gen,holder,plan,accepted,events>>
Change == /\ stage # "done" /\ gen < 2 /\ gen' = gen+1
          /\ UNCHANGED <<stage,plan,holder,accepted,lost,events>>
Claim == /\ stage # "done" /\ ~holder /\ holder' = TRUE
         /\ UNCHANGED <<stage,plan,gen,accepted,lost,events>>
Writer == /\ stage = "ready" /\ stage' = "done"
          /\ accepted' = ~holder /\ events' = IF holder THEN events ELSE events+1
          /\ plan' = IF ~holder /\ plan # gen THEN gen ELSE plan
          /\ UNCHANGED <<holder,gen,lost>>
Work == Start \/ Ready \/ Writer
Next == Work \/ Crash \/ Change \/ Claim \/ (stage = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)
Safe == /\ (accepted => (plan = gen /\ ~holder /\ stage = "done"))
        /\ events = (IF accepted THEN 1 ELSE 0)
Complete == <>(stage = "done")
===================================================================
