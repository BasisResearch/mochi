----------------------------- MODULE Mode -----------------------------
EXTENDS Naturals
VARIABLES mode, phase, gen, base, batch, published, retries, lost, cost, history
vars == <<mode, phase, gen, base, batch, published, retries, lost, cost, history>>
Init == /\ mode \in 0..1 /\ phase = "read" /\ gen = 0 /\ base = 0
        /\ batch = 0 /\ published = 0 /\ retries = 0 /\ lost = 0
        /\ cost = 0 /\ history \in {0, 2259, 1000000}
Read == /\ phase = "read" /\ base' = gen /\ phase' = "preview"
        /\ batch' = 0 /\ cost' = 0
        /\ UNCHANGED <<published,gen,retries,lost>>
Preview == /\ phase = "preview" /\ batch' = 1 /\ cost' = 1 /\ phase' = "finish"
           /\ UNCHANGED <<published,gen,base,retries,lost>>
Finish == /\ phase = "finish" /\ batch' = 1 + mode /\ cost' = cost + mode
          /\ phase' = "check" /\ UNCHANGED <<published,gen,base,retries,lost>>
Check == /\ phase = "check" /\ phase' \in {"reject","commit"}
         /\ UNCHANGED <<published,gen,base,batch,retries,lost,cost>>
Commit == /\ phase = "commit"
          /\ IF base = gen
             THEN /\ published' = batch /\ phase' = "done" /\ retries' = retries
             ELSE /\ phase' = "read" /\ retries' = retries+1 /\ UNCHANGED published
          /\ UNCHANGED <<gen,base,batch,lost,cost>>
Move == /\ gen = 0 /\ gen' = 1
        /\ UNCHANGED <<base,phase,batch,published,retries,lost,cost>>
Lose == /\ lost = 0 /\ lost' = 1 /\ phase' = "read"
        /\ UNCHANGED <<base,gen,batch,published,retries,cost>>
Terminal == phase \in {"done","reject"}
Step == /\ ~Terminal /\ (Read \/ Preview \/ Finish \/ Check \/ Commit \/ Move \/ Lose)
        /\ UNCHANGED <<mode,history>>
Spec == Init /\ [][Step \/ (Terminal /\ UNCHANGED vars)]_vars /\ WF_vars(Step)
Atomic == IF phase = "done" THEN published = 1 + mode /\ base = gen ELSE published = 0
AppendBound == cost = batch /\ batch <= 1 + mode /\ retries <= 1
Complete == <>Terminal
=======================================================================
