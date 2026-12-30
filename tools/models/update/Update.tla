----------------------------- MODULE Update -----------------------------
EXTENDS Naturals
CONSTANTS Clients, Limit, Guard, Deadline
VARIABLES phase, owner, observed, live, cache, fetched, age, image, peak
vars == <<phase,owner,observed,live,cache,fetched,age,image,peak>>
Init ==
  /\ phase = [c \in Clients |-> "check"] /\ owner = 0
  /\ observed = [c \in Clients |-> 0]
  /\ live = 1 /\ peak = 1 /\ cache = {} /\ fetched = [b \in 1..3 |-> 0]
  /\ age = 0 /\ image = [c \in Clients |-> 0]
Protocol(b) == IF b = 3 THEN 2 ELSE 1
Active(c) == phase[c] \notin {"ran","failed"}
Move(c,p) == phase' = [phase EXCEPT ![c] = p]
Check(c) ==
  /\ phase[c] = "check"
  /\ \E b \in 1..3 : observed' = [observed EXCEPT ![c] = b]
  /\ Move(c,"wait")
  /\ UNCHANGED <<owner,live,cache,fetched,image,peak>>
Lock(c) ==
  /\ phase[c] = "wait" /\ owner = 0 /\ owner' = c
  /\ Move(c,IF observed[c] <= live THEN "ready"
            ELSE IF observed[c] \in cache THEN "install" ELSE "download")
  /\ UNCHANGED <<observed,live,cache,fetched,image,peak>>
Verified(c) ==
  /\ phase[c] = "download" /\ Move(c,"install")
  /\ cache' = cache \cup {observed[c]}
  /\ fetched' = [fetched EXCEPT ![observed[c]] = @ + 1]
  /\ UNCHANGED <<observed,live,image,owner,peak>>
Publish(c) ==
  /\ phase[c] = "install" /\ observed[c] \in cache
  /\ live' = observed[c] /\ peak' = IF peak < live' THEN live' ELSE peak
  /\ Move(c,"ready") /\ UNCHANGED <<observed,cache,fetched,image,owner>>
Finish(c,success) ==
  /\ Active(c)
  /\ LET run == IF Guard THEN observed[c] # 0 /\ Protocol(live) >= Protocol(observed[c])
                  ELSE TRUE
     IN /\ Move(c, IF run THEN "ran" ELSE "failed")
        /\ image' = [image EXCEPT ![c] = IF run THEN live ELSE 0]
  /\ owner' = IF owner = c THEN 0 ELSE owner
  /\ success => phase[c] = "ready"
  /\ UNCHANGED <<observed,live,cache,fetched,peak>>
Step(c) == Check(c) \/ Lock(c) \/ Verified(c) \/ Publish(c) \/ Finish(c,TRUE) \/ Finish(c,FALSE)
Done == \A c \in Clients : ~Active(c)
Tick ==
  /\ ~Done /\ age' = age + 1
  /\ phase' = [c \in Clients |-> IF Deadline /\ age' >= Limit /\ Active(c) THEN "failed" ELSE phase[c]]
  /\ owner' = IF Deadline /\ age' >= Limit THEN 0 ELSE owner
  /\ UNCHANGED <<observed,live,cache,fetched,image,peak>>
Next == ((\E c \in Clients : Step(c)) /\ UNCHANGED age) \/ Tick \/ (Done /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Tick)
NoRollback == live = peak
VerifiedOnly == live = 1 \/ live \in cache
Shared == \A b \in 1..3 : fetched[b] <= 1
ProtocolFloor == \A c \in Clients : phase[c] = "ran" =>
  observed[c] # 0 /\ Protocol(image[c]) >= Protocol(observed[c])
Bounded == age < Limit \/ (age = Limit /\ Done)
Exclusive == \A c \in Clients : phase[c] \in {"download","install","ready"} <=> owner = c
Progress == <>Done
=========================================================================
