---------------------------- MODULE Update ----------------------------
EXTENDS Naturals
CONSTANTS Clients, Last, Recheck
VARIABLES installed, peak, phase, offered, verified, owner, runs, image
vars == <<installed, peak, phase, offered, verified, owner, runs, image>>
Init ==
  /\ installed = 1 /\ peak = 1 /\ owner = 0
  /\ phase = [c \in Clients |-> "check"]
  /\ offered = [c \in Clients |-> 0]
  /\ verified = {} /\ runs = [c \in Clients |-> 0]
  /\ image = [c \in Clients |-> 0]
Move(c, p) == phase' = [phase EXCEPT ![c] = p]
Check(c) ==
  /\ phase[c] = "check" /\ \E b \in 1..Last :
        /\ offered' = [offered EXCEPT ![c] = b]
        /\ Move(c, IF b > 1 THEN "download" ELSE "ready")
  /\ UNCHANGED <<installed, peak, verified, owner, runs, image>>
Download(c) ==
  /\ phase[c] = "download" /\ Move(c, "verify")
  /\ UNCHANGED <<installed, peak, offered, verified, owner, runs, image>>
Verify(c) ==
  /\ phase[c] = "verify" /\ Move(c, "wait")
  /\ verified' = verified \cup {c}
  /\ UNCHANGED <<installed, peak, offered, owner, runs, image>>
Acquire(c) ==
  /\ phase[c] = "wait" /\ owner = 0
  /\ owner' = c /\ Move(c, "locked")
  /\ UNCHANGED <<installed, peak, offered, verified, runs, image>>
Publish(c) ==
  /\ phase[c] = "locked" /\ owner = c
  /\ installed' = IF Recheck /\ installed >= offered[c] THEN installed ELSE offered[c]
  /\ peak' = IF installed' > peak THEN installed' ELSE peak
  /\ owner' = 0 /\ Move(c,"ready")
  /\ UNCHANGED <<offered, verified, runs, image>>
\* Offline, interrupted download, bad verification, or death before rename.
Abort(c) ==
  /\ phase[c] \in {"check","download","verify","wait","locked"}
  /\ Move(c,"fallback") /\ owner' = IF owner = c THEN 0 ELSE owner
  /\ UNCHANGED <<installed, peak, offered, verified, runs, image>>
Dispatch(c) ==
  /\ phase[c] \in {"ready","fallback"} /\ Move(c,"running")
  /\ runs' = [runs EXCEPT ![c] = @ + 1]
  /\ image' = [image EXCEPT ![c] = IF phase[c] = "fallback" THEN 1 ELSE installed]
  /\ UNCHANGED <<installed, peak, offered, verified, owner>>
Finish(c) ==
  /\ phase[c] = "running" /\ Move(c,"done")
  /\ UNCHANGED <<installed, peak, offered, verified, owner, runs, image>>
Step(c) == Check(c) \/ Download(c) \/ Verify(c) \/ Acquire(c) \/ Publish(c)
           \/ Abort(c) \/ Dispatch(c) \/ Finish(c)
Done == \A c \in Clients : phase[c] = "done"
Next == (\E c \in Clients : Step(c)) \/ (Done /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ \A c \in Clients : WF_vars(Step(c))
Complete == {installed} \subseteq ({1} \cup {offered[c] : c \in verified})
NoRollback == installed = peak
Once == \A c \in Clients : runs[c] = IF phase[c] \in {"running","done"} THEN 1 ELSE 0
Current == \A c \in Clients : phase[c] = "ready" => installed >= offered[c]
Exclusive == \A c \in Clients : (phase[c] = "locked") <=> (owner = c)
Stable == \A c \in Clients : \A b \in 1..Last : [](image[c] = b => [](image[c] = b))
Progress == <>Done
=======================================================================
