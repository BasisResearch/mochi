---------------- MODULE Upload ----------------
EXTENDS Naturals
CONSTANT Marker
Version == 4
\* One logical request. A route can change servers between discovery and POST.
VARIABLES phase, advertised, capable, packed, receiver, valid, authorized,
          wireFits, plainFits, sent, admitted
vars == <<phase, advertised, capable, packed, receiver, valid, authorized,
          wireFits, plainFits, sent, admitted>>
Init == /\ phase = "discovery" /\ sent = 0 /\ admitted = 0 /\ packed = FALSE
        /\ advertised \in BOOLEAN /\ capable \in BOOLEAN /\ receiver \in BOOLEAN
        /\ valid \in BOOLEAN /\ authorized \in BOOLEAN
        /\ wireFits \in BOOLEAN /\ plainFits \in BOOLEAN
Discover == /\ phase = "discovery" /\ phase' = "post"
            /\ packed' = (advertised /\ capable)
            /\ UNCHANGED <<sent,admitted>>
Post == /\ phase = "post" /\ phase' = "receive" /\ sent' = sent + 1
        /\ UNCHANGED <<packed,admitted>>
\* A legacy parser rejects the marker as an unknown version. For packed bodies
\* valid models a single complete stream and exact length, assuming a lossless codec.
Receive == /\ phase = "receive"
           /\ IF authorized /\ wireFits /\ (~packed \/ receiver) /\ plainFits /\ valid
                 THEN /\ admitted' = admitted + 1 /\ phase' = "reply"
                 ELSE /\ admitted' = admitted /\ phase' = "failed"
           /\ UNCHANGED <<packed,sent>>
Reply == /\ phase = "reply" /\ phase' = "done" /\ UNCHANGED <<packed,sent,admitted>>
Loss == /\ phase \in {"discovery","post","receive","reply"}
        /\ phase' = "failed" /\ UNCHANGED <<packed,sent,admitted>>
Terminal == phase \in {"done","failed"}
Progress == /\ Discover \/ Post \/ Receive \/ Reply \/ Loss
            /\ UNCHANGED <<advertised,capable,receiver,valid,authorized,wireFits,plainFits>>
Spec == Init /\ [][Progress \/ (Terminal /\ UNCHANGED vars)]_vars /\ WF_vars(Progress)
\* On a mismatch the legacy server echoes the leading byte. The client
\* upgrade hook may re-execute the command if that byte is newer.
NoUpgradeReplay == (phase = "receive" /\ packed /\ ~receiver) => Marker < Version
Once == admitted <= sent /\ sent <= 1
Safe == admitted > 0 => authorized /\ valid /\ plainFits /\ wireFits /\ (~packed \/ receiver)
Negotiated == packed => advertised /\ capable
Success == phase = "done" => admitted = 1
Finishes == <>Terminal
================================================
