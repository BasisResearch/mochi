----------------------------- MODULE LateStale -----------------------------
\* A landing from an old base whose file main has replaced must not be clean.
\* File inode 1 is the file on the old base. A settling merge (or any landing
\* that makes the file again) removes the inode at the path and puts a new one there.
\* A late landing edits inode 1. It is planned on some version of main and committed
\* later. Its read set is its captured reads, and, with ReadsNew, the file main has
\* at the path when that is not the inode it edits.
\* Replan = TRUE: a commit whose plan is not on the current main plans again (CAS).
EXTENDS Naturals, FiniteSets
CONSTANTS Late, MaxFile, ReadsNew, Replan
VARIABLES cur, wrote, version, plan, flag, landedAt
vars == <<cur, wrote, version, plan, flag, landedAt>>
\* cur: the inode at the path, 0 when removed. wrote: inodes written by changes
\* the late landings have not seen. plan[l]: <<version, reads>>.
None == <<0, {}>>
Init == /\ cur = 1 /\ wrote = {} /\ version = 1
        /\ plan = [l \in Late |-> None] /\ flag = [l \in Late |-> "none"]
        /\ landedAt = [l \in Late |-> 0]
Next1 == CHOOSE n \in 1..(MaxFile + 1) : n = Cardinality({x \in 1..MaxFile : x \in wrote \/ x = 1}) + 1
Remake == /\ cur # 0 /\ Next1 <= MaxFile
          /\ cur' = Next1 /\ wrote' = wrote \cup {Next1} /\ version' = version + 1
          /\ UNCHANGED <<plan, flag, landedAt>>
\* An unseen edit of the same inode: merges line by line, and stays as it was.
Edit == /\ cur # 0 /\ version < MaxFile + 2 /\ wrote' = wrote \cup {cur}
        /\ version' = version + 1 /\ UNCHANGED <<cur, plan, flag, landedAt>>
\* captured: whether the agent's own read of the file was recorded.
Reads(captured) == (IF captured THEN {1} ELSE {})
                   \cup (IF ReadsNew /\ cur \notin {0, 1} THEN {cur} ELSE {})
Plan(l) == /\ flag[l] = "none" /\ \E c \in BOOLEAN : plan' = [plan EXCEPT ![l] = <<version, Reads(c)>>]
           /\ UNCHANGED <<cur, wrote, version, flag, landedAt>>
Commit(l) == /\ flag[l] = "none" /\ plan[l] # None /\ (Replan => plan[l][1] = version)
             /\ flag' = [flag EXCEPT ![l] = IF plan[l][2] \cap wrote # {} THEN "stale" ELSE "clean"]
             /\ landedAt' = [landedAt EXCEPT ![l] = cur]
             /\ version' = version + 1
             /\ UNCHANGED <<cur, wrote, plan>>
Next == Remake \/ Edit \/ \E l \in Late : Plan(l) \/ Commit(l)
Spec == Init /\ [][Next]_vars
\* The edit went to inode 1 while main shows another file there: it is lost.
LostIsStale == \A l \in Late : flag[l] = "clean" => landedAt[l] \in {0, 1}
\* No new noise: with the file still the one it read, stale needs an unseen write to it.
StaleHasCause == \A l \in Late : flag[l] = "stale" => (landedAt[l] # 1 \/ 1 \in wrote)
=============================================================================
