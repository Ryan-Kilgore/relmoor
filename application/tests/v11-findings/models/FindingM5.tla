------------------------------- MODULE FindingM5 -------------------------------
EXTENDS Naturals

CONSTANTS Policy, Omit
VARIABLES phase, did, busy, oldMem, seen, member, move,
          gate, leftDone, peerBit, leftMem, peerMem, sched, supplies,
          obs, cmd, parity

flight == <<phase, did, busy, oldMem, seen, member>>
rankPlant == <<gate, leftDone, peerBit, leftMem, peerMem, sched, supplies>>
rankPending == {"first", "neutral", "addressed"}
flightStates == {"fresh", "pending", "settled"}

Init ==
  /\ phase = IF Policy = "rank" THEN "first" ELSE "fresh"
  /\ did = FALSE /\ busy = FALSE /\ oldMem = FALSE /\ seen = FALSE /\ member = FALSE
  /\ move = IF Policy = "rank" THEN "awaitService" ELSE "prepare"
  /\ gate = (Policy = "rank") /\ leftDone = FALSE /\ peerBit = FALSE
  /\ leftMem = FALSE /\ peerMem = FALSE /\ sched = FALSE /\ supplies = 0
  /\ obs = "init" /\ cmd = "init" /\ parity = FALSE

Mark(command, reply) ==
  /\ cmd' = command
  /\ obs' = reply
  /\ parity' = ~parity

OldOffer(b) == IF b THEN "oldServiceTrue" ELSE "oldServiceFalse"
Boot(h, sharedBusy) == ~(sharedBusy /\ h # <<>>)
NewOffer(ackSeen) ==
  IF ~ackSeen \/ Policy = "continue" THEN "service"
  ELSE IF Policy = "guess" THEN "stopFalse" ELSE "stopUnknown"

InCertificate(p, b, m) ==
  \/ /\ p = "pending" /\ ~m
     /\ ~((Omit = "false" /\ ~b) \/ (Omit = "true" /\ b))
  \/ p = "settled" /\ m

Prepare ==
  /\ phase = "fresh" /\ move = "prepare"
  /\ \E b \in BOOLEAN :
      LET m == Boot(<<"cut">>, TRUE) IN
      /\ phase' = "pending" /\ busy' = TRUE /\ did' = b /\ oldMem' = b
      /\ seen' = m /\ member' = InCertificate("pending", b, m)
      /\ move' = IF Policy = "old" THEN OldOffer(b) ELSE NewOffer(m)
  /\ Mark(move, "cut") /\ UNCHANGED rankPlant

OldService ==
  /\ move = OldOffer(did) /\ phase = "pending"
  /\ phase' = "settled" /\ busy' = FALSE /\ oldMem' = did
  /\ UNCHANGED <<did, seen, member, rankPlant, move>>
  /\ Mark(move, "oldAck")

NewService ==
  /\ move = "service" /\ phase \in {"pending", "settled"}
  /\ phase' = "settled" /\ busy' = FALSE /\ seen' = TRUE
  /\ member' = InCertificate("settled", did, TRUE)
  /\ move' = NewOffer(TRUE)
  /\ UNCHANGED <<did, oldMem, rankPlant>>
  /\ Mark(move, "newAck")

\* The old reception does not address a port. All its actual rows are admitted.
\* Transfer only at the one-reply cut; on other prefixes keep the old policy.
RankBoot(h, g) == <<FALSE, TRUE, FALSE>>

RightDelivered ==
  /\ phase \in {"first", "neutral"} /\ move = "awaitService"
  /\ gate' = FALSE /\ peerBit' = ~peerBit
  /\ IF phase = "first"
     THEN LET m == RankBoot(<<"rightDelivered">>, FALSE) IN
          /\ phase' = "addressed" /\ move' = "leftAwaitService"
          /\ leftMem' = m[1] /\ peerMem' = m[2] /\ sched' = m[3]
     ELSE /\ phase' = "neutral" /\ UNCHANGED <<move, leftMem, peerMem, sched>>
  /\ UNCHANGED <<did, busy, oldMem, seen, member, leftDone, supplies>>
  /\ Mark(move, "rightDelivered")

RightDeferred ==
  /\ phase \in {"first", "neutral"} /\ move = "awaitService"
  /\ phase' = "neutral"
  /\ UNCHANGED <<did, busy, oldMem, seen, member, rankPlant, move>>
  /\ Mark(move, "rightDeferred")

LeftDeferred ==
  /\ phase \in rankPending
  /\ phase' = IF phase = "first" THEN "neutral" ELSE phase
  /\ UNCHANGED <<did, busy, oldMem, seen, member, rankPlant, move>>
  /\ Mark(move, "leftDeferred")

LeftPrepared ==
  /\ phase \in rankPending /\ gate /\ ~leftDone
  /\ phase' = IF phase = "first" THEN "neutral" ELSE phase
  /\ gate' = FALSE /\ supplies' = supplies + 1
  /\ UNCHANGED <<did, busy, oldMem, seen, member, leftDone, peerBit,
                 leftMem, peerMem, sched, move>>
  /\ Mark(move, "leftPrepared")

LeftFinished ==
  /\ phase \in rankPending /\ ~gate /\ ~leftDone
  /\ phase' = IF phase = "addressed" THEN "transferredStop" ELSE "neutralStop"
  /\ leftDone' = TRUE /\ leftMem' = TRUE /\ supplies' = supplies + 1
  /\ sched' = (phase = "addressed") /\ move' = "stopDone"
  /\ UNCHANGED <<did, busy, oldMem, seen, member, gate, peerBit, peerMem>>
  /\ Mark(move, "leftFinished")

Next ==
  \/ Prepare
  \/ OldService
  \/ NewService
  \/ RightDelivered
  \/ RightDeferred
  \/ LeftDeferred
  \/ LeftPrepared
  \/ LeftFinished

FlightShape == phase \in flightStates =>
  /\ busy = (phase = "pending")
  /\ phase # "fresh" => oldMem = did
  /\ phase # "fresh" /\ Policy # "old" =>
       /\ seen = (phase = "settled")
       /\ move = NewOffer(seen)
       /\ member = InCertificate(phase, did, seen)

UnknownSafety ==
  /\ move = "stopUnknown" => phase = "settled"
  /\ member /\ phase = "pending" =>
       move = "service" /\ InCertificate("settled", did, TRUE)

CutCoverage == phase = "pending" => member
GuessTruth == move = "stopFalse" => phase = "settled" /\ ~did

Rank(g, done) == IF done THEN 0 ELSE IF g THEN 2 ELSE 1
InLocalCert(g, done, m) ==
  <<g, done, m>> \in {<<TRUE,FALSE,FALSE>>, <<FALSE,FALSE,FALSE>>,
                        <<TRUE,TRUE,TRUE>>, <<FALSE,TRUE,TRUE>>}
InPeerCert(g, b, m) == <<g, b, m>> \in BOOLEAN \X BOOLEAN \X BOOLEAN

RankSafety ==
  /\ phase \in {"addressed", "transferredStop"} =>
       /\ InLocalCert(gate, leftDone, leftMem) /\ InPeerCert(gate, peerBit, peerMem)
       /\ Rank(gate, leftDone) + supplies = 1
       /\ move = IF sched THEN "stopDone" ELSE "leftAwaitService"
  /\ move = "stopDone" => leftDone

================================================================================
