------------------------------ MODULE Settle ------------------------------
\* One file. Position p holds the copies of line p; a copy is <<p, owner>>.
\* Sides replace the same base lines by the same new text, so the copies at one
\* position are byte-identical and differ only in id. One history is read in two
\* worlds: a plain merge adds nothing; a settling merge deletes the copies whose
\* text another, kept copy already shows.
\* Recreate = TRUE: a settled file is made again under a new inode from the agreed
\* bytes (owner New), as `mochi resolve` does; an edit landed on the removed inode
\* is reported as dropped. FALSE: the lowest side is kept, the other copies go.
\* Refresh = TRUE: a landing composes onto main first (a --base head workspace).
\* Refresh = FALSE: a deliberate fork (--base N), landed on its own old base.
EXTENDS Naturals, FiniteSets
CONSTANTS Pos, Sides, Late, Refresh, Recreate
VARIABLES landed, pend, merged, settled, delS, lateDel, flagP, flagS
vars == <<landed, pend, merged, settled, delS, lateDel, flagP, flagS>>
None == 99
New == 50
Has(o) == o \in landed \/ (Recreate /\ o = New /\ settled)
Min(S) == CHOOSE x \in S : \A y \in S : x <= y
LiveP(ds, p) == {s \in landed : \A l \in Late : <<p, s>> \notin ds[l]}
LiveS(ds, p) == {o \in landed \cup {New} : Has(o) /\ <<p, o>> \notin delS
                    /\ \A l \in Late : <<p, o>> \notin ds[l]}
CleanP(ds) == \A p \in Pos : Cardinality(LiveP(ds, p)) <= 1
CleanS(ds) == \A p \in Pos : Cardinality(LiveS(ds, p)) <= 1
Untouched == \A l \in Late : lateDel[l] = {}
Init == /\ landed = {} /\ merged = FALSE /\ settled = FALSE /\ delS = {}
        /\ pend = [l \in Late |-> None] /\ lateDel = [l \in Late |-> {}]
        /\ flagP = [l \in Late |-> "none"] /\ flagS = [l \in Late |-> "none"]
LandSide(s) == /\ s \notin landed /\ ~merged /\ landed' = landed \cup {s}
               /\ UNCHANGED <<pend, merged, settled, delS, lateDel, flagP, flagS>>
\* A worker checks out side s's own snapshot.
Open(l, s) == /\ pend[l] = None /\ flagP[l] = "none" /\ s \in landed
              /\ pend' = [pend EXCEPT ![l] = s]
              /\ UNCHANGED <<landed, merged, settled, delS, lateDel, flagP, flagS>>
\* The merge sees every landed change and settles only if the sides agree.
Merge == /\ ~merged /\ Cardinality(landed) > 1 /\ merged' = TRUE
         /\ settled' = Untouched
         /\ delS' = IF ~Untouched THEN {}
                    ELSE {<<p, s>> : p \in Pos, s \in IF Recreate THEN landed ELSE landed \ {Min(landed)}}
         /\ UNCHANGED <<landed, pend, lateDel, flagP, flagS>>
\* The worker deletes lines D. A composed landing diffs against main's one
\* text, so it deletes every live copy; a fork deletes only the copy it read.
LandLate(l, D) ==
  /\ pend[l] # None /\ D # {}
  /\ Refresh => merged \/ Cardinality(landed) = 1
  /\ LET cs == IF Refresh THEN {<<p, x>> : p \in D, x \in landed \cup {New}}
               ELSE {<<p, pend[l]>> : p \in D}
         ds == [lateDel EXCEPT ![l] = cs]
         Dropped == Recreate /\ settled /\ ~Refresh
     IN /\ lateDel' = ds
        /\ flagP' = [flagP EXCEPT ![l] = IF CleanP(ds) THEN "clean" ELSE "conflicted"]
        /\ flagS' = [flagS EXCEPT ![l] = IF CleanS(ds) /\ ~Dropped THEN "clean" ELSE "conflicted"]
  /\ pend' = [pend EXCEPT ![l] = None]
  /\ UNCHANGED <<landed, merged, settled, delS>>
Next == Merge \/ (\E s \in Sides : LandSide(s))
        \/ \E l \in Late : (\E s \in Sides : Open(l, s)) \/ (\E D \in SUBSET Pos : LandLate(l, D))
Spec == Init /\ [][Next]_vars
\* A deletion is lost when, at its landing, a copy of the deleted line is still
\* shown. A side that forks off later is a new writer, so only judge when merged.
Meant(l, p) == \E s \in Sides : <<p, s>> \in lateDel[l]
SilentP(l) == merged /\ flagP[l] = "clean" /\ \E p \in Pos : Meant(l, p) /\ LiveP(lateDel, p) # {}
SilentS(l) == merged /\ flagS[l] = "clean" /\ \E p \in Pos : Meant(l, p) /\ LiveS(lateDel, p) # {}
\* Settling loses nothing silently that a plain merge would have reported.
NoNewLoss == \A l \in Late : SilentS(l) => SilentP(l)
\* The stronger claims.
NoLossPlain == \A l \in Late : ~SilentP(l)
NoLossSettle == \A l \in Late : ~SilentS(l)
\* Settling alone never removes the last copy, and leaves one of each line.
Kept == \A p \in Pos : (Untouched /\ LiveP(lateDel, p) # {}) => LiveS(lateDel, p) # {}
Settled == (merged /\ Untouched) => CleanS(lateDel)
===========================================================================
