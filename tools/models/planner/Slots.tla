--------------------------- MODULE Slots -------------------------------
EXTENDS Naturals, FiniteSets
CONSTANT Split
VARIABLES cap, wait, run, total, autos, lost
vars == <<cap,wait,run,total,autos,lost>>
Auto == {1,2}
Agent == {3,4}
Cheap == {5}
Reserve == {6}
Jobs == Auto \cup Agent \cup Cheap \cup Reserve
Init == /\ cap \in {1,2,3,4,8}
        /\ wait = Jobs /\ run = {} /\ total = 0 /\ autos = 0 /\ lost = FALSE
Ordinary == IF cap > 1 THEN cap-1 ELSE 1
AutoLimit == IF cap > 2 THEN cap-2 ELSE 1
Can(j) == IF j \in Auto THEN
             IF Split THEN total < AutoLimit /\ autos < 1 ELSE total < 1
          ELSE IF j \in Agent THEN total < Ordinary ELSE total < cap
Take(j) == /\ j \in wait /\ Can(j)
           /\ run' = run \cup {j} /\ wait' = wait \ {j}
           /\ total' = total+1 /\ autos' = IF j \in Auto THEN autos+1 ELSE autos
           /\ UNCHANGED <<cap,lost>>
Drop(j,fail) == /\ j \in run /\ (fail => ~lost)
                /\ run' = run \ {j} /\ wait' = IF fail THEN wait \cup {j} ELSE wait
                /\ total' = total-1 /\ autos' = IF j \in Auto THEN autos-1 ELSE autos
                /\ lost' = (lost \/ fail) /\ UNCHANGED cap
Done == run = {} /\ wait = {}
Step(j) == Take(j) \/ Drop(j,FALSE)
Next == (\E j \in Jobs: Step(j) \/ Drop(j,TRUE)) \/ (Done /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ (\A j \in Jobs: WF_vars(Step(j)))
Counts == /\ total = Cardinality(run) /\ total <= cap
          /\ autos = Cardinality(run \cap Auto) /\ autos <= 1 /\ run \cap wait = {}
Opportunity == (autos = 0 /\ total < AutoLimit) => Can(1)
Complete == <>Done
===================================================================
