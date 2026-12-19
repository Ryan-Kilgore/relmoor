---- MODULE FindingM1 ----
EXTENDS Naturals

CONSTANTS Mode, Weak, ReadDid, ReadFlight
VARIABLES plant, phase, obs, cmd, edge

StartPermitted(p) == ~p.rejected
CanNotice(p) == ~p.rejected /\ (Weak \/ ~p.launched)
OpenObserve(p) == StartPermitted(p) /\ (CanNotice(p) \/ ~p.earlier)
RemoteMove(n) == IF n = 0 THEN "dispatch" ELSE IF n < 4 THEN "poll" ELSE "notCommitted"

Init ==
    /\ phase = 0
    /\ obs = "init"
    /\ cmd = "init"
    /\ edge = FALSE
    /\ plant = IF Mode = "start"
               THEN LET s == [earlier |-> FALSE, launched |-> FALSE, rejected |-> FALSE,
                              observeOpen |-> FALSE]
                    IN [s EXCEPT !.observeOpen = OpenObserve(s)]
               ELSE IF Mode = "readback"
               THEN [did |-> ReadDid, inFlight |-> ReadFlight, waiting |-> TRUE]
               ELSE IF Mode = "remote"
               THEN [wire |-> "idle", effect |-> FALSE, fenced |-> FALSE, joined |-> FALSE,
                     control |-> RemoteMove(0)]
               ELSE [parent |-> 2, credit |-> 0, wire |-> FALSE, effect |-> FALSE,
                     completed |-> FALSE, fenced |-> FALSE, joined |-> FALSE]

\* Last-edge metadata makes distinct command/observation pairs survive a
\* strict DOT graph. Parity also preserves genuinely stuttering offers.
Row(c, o, p, n) ==
    /\ plant' = p
    /\ phase' = n
    /\ obs' = o
    /\ cmd' = c
    /\ edge' = ~edge

\* Union of the two initial receiver choices. After the first observation,
\* any continuing receiver offers observe, and a rejection ends the run.
StartRow(c, o, p) == Row(c, o, [p EXCEPT !.observeOpen = OpenObserve(p)], 1)

StartLaunch ==
    /\ Mode = "start" /\ phase = 0 /\ StartPermitted(plant) /\ ~plant.launched
    /\ StartRow("StartLaunch", "launched", [plant EXCEPT !.launched = TRUE])

StartObserve ==
    /\ Mode = "start" /\ StartPermitted(plant)
    /\ \/ /\ ~plant.earlier
          /\ StartRow("StartObserve", "earlierCommit", [plant EXCEPT !.earlier = TRUE])
       \/ /\ CanNotice(plant)
          /\ StartRow("StartObserve", "notStarted", [plant EXCEPT !.rejected = TRUE])

\* The read sees did, not the eventual outcome. A racing write can change
\* only the settled bit of the same negative snapshot.
Readback ==
    /\ Mode = "readback" /\ plant.waiting
    /\ LET reply == IF plant.did THEN "readbackDone" ELSE "readbackNotDone"
           settled == [plant EXCEPT !.waiting = FALSE, !.inFlight = FALSE]
       IN \/ Row("Readback", reply, settled, 1)
          \/ /\ ~plant.did /\ plant.inFlight
             /\ Row("Readback", reply, [settled EXCEPT !.did = TRUE], 1)

JoinedReply == IF plant.effect THEN "joinedCommitted" ELSE "joinedNotCommitted"

\* One dispatch, then three recipient offers: the cut of the lossy guess
\* policy. Every offer has actual normal and crash alternatives. A loss
\* clears the wire, not the recipient's effect/fence/join state.
RemoteRow(c, o, p) == Row(c, o, [p EXCEPT !.control = RemoteMove(phase + 1)], phase + 1)

RemoteDispatch ==
    /\ Mode = "remote" /\ RemoteMove(phase) = "dispatch"
    /\ \/ RemoteRow("RemoteDispatch", "sent", [plant EXCEPT !.wire = "pending"])
       \/ RemoteRow("RemoteDispatch", "none", plant)

RemotePoll ==
    /\ Mode = "remote" /\ RemoteMove(phase) = "poll"
    /\ \/ RemoteRow("RemotePoll", "waiting", plant)
       \/ RemoteRow("RemotePoll", "fenced", [plant EXCEPT !.fenced = TRUE])
       \/ RemoteRow("RemotePoll", "none", [plant EXCEPT !.wire = "idle"])
       \/ IF plant.wire = "pending"
          THEN LET p == IF plant.fenced THEN [plant EXCEPT !.wire = "idle"]
                        ELSE [plant EXCEPT !.wire = "receipt", !.effect = TRUE]
               IN RemoteRow("RemotePoll", "completed", p)
          ELSE RemoteRow("RemotePoll", JoinedReply, [plant EXCEPT !.fenced = TRUE, !.joined = TRUE])

\* Addressed child-one slice of the split source, query/key zero. At each
\* command the source can defer, act, or lose the wire. Child two does not
\* receive a command in this slice. At the finite phase cap a continuing
\* policy may still repeat join; only the visible joined reply stops it.
SplitStep(c, o, p) ==
    LET n == IF phase < 6 THEN phase + 1 ELSE phase
    IN \/ Row(c, "waiting", plant, n)
       \/ Row(c, "none", [plant EXCEPT !.wire = FALSE], n)
       \/ Row(c, o, p, n)

SplitGrant ==
    /\ Mode = "split-join" /\ phase = 0
    /\ IF plant.credit = 0 /\ plant.parent > 0
       THEN SplitStep("SplitGrant", "granted", [plant EXCEPT !.parent = @ - 1, !.credit = 1])
       ELSE SplitStep("SplitGrant", "waiting", plant)

SplitDispatch ==
    /\ Mode = "split-join" /\ phase = 1
    /\ IF ~plant.wire /\ plant.credit > 0 /\ ~plant.joined
       THEN SplitStep("SplitDispatch", "dispatched", [plant EXCEPT !.wire = TRUE])
       ELSE SplitStep("SplitDispatch", "waiting", plant)

SplitCommit ==
    /\ Mode = "split-join" /\ phase = 2
    /\ IF ~plant.wire THEN SplitStep("SplitCommit", "waiting", plant)
       ELSE IF plant.credit = 0 \/ plant.fenced
       THEN SplitStep("SplitCommit", "rejected", [plant EXCEPT !.wire = FALSE])
       ELSE IF plant.effect
       THEN SplitStep("SplitCommit", "deduplicated", [plant EXCEPT !.wire = FALSE, !.completed = TRUE])
       ELSE SplitStep("SplitCommit", "applied", [plant EXCEPT !.effect = TRUE, !.completed = TRUE])

SplitFence ==
    /\ Mode = "split-join" /\ phase \in {3, 4}
    /\ SplitStep("SplitFence", "fenced", [plant EXCEPT !.fenced = TRUE])

SplitJoin ==
    /\ Mode = "split-join" /\ phase \in {5, 6} /\ ~plant.joined
    /\ IF plant.fenced /\ ~plant.wire
       THEN SplitStep("SplitJoin", JoinedReply, [plant EXCEPT !.joined = TRUE])
       ELSE SplitStep("SplitJoin", "waiting", plant)

Next == \/ StartLaunch \/ StartObserve \/ Readback \/ RemoteDispatch \/ RemotePoll
        \/ SplitGrant \/ SplitDispatch \/ SplitCommit \/ SplitFence \/ SplitJoin

Bit == BOOLEAN
TypeOK ==
    /\ edge \in Bit
    /\ CASE Mode = "start" ->
              (plant \in [earlier: Bit, launched: Bit, rejected: Bit, observeOpen: Bit] /\ phase \in 0..1)
           [] Mode = "readback" ->
              (plant \in [did: Bit, inFlight: Bit, waiting: Bit] /\ phase \in 0..1)
           [] Mode = "remote" ->
              (plant \in [wire: {"idle", "pending", "receipt"}, effect: Bit, fenced: Bit, joined: Bit,
                          control: {"dispatch", "poll", "notCommitted"}] /\ phase \in 0..4)
           [] Mode = "split-join" ->
              (plant \in [parent: 0..2, credit: 0..1, wire: Bit, effect: Bit,
                          completed: Bit, fenced: Bit, joined: Bit] /\ phase \in 0..6)

GuardedNotice == plant.rejected => ~plant.launched
StartReady == plant.observeOpen = OpenObserve(plant)
ReadSettles == plant.waiting = (phase = 0) /\ (~plant.waiting => ~plant.inFlight)
RemoteJoinSound ==
    /\ (plant.joined => plant.fenced)
    /\ plant.control = RemoteMove(phase)
SplitJoinSound ==
    /\ plant.parent + plant.credit = 2
    /\ plant.completed = plant.effect
    /\ (plant.joined => (plant.fenced /\ ~plant.wire /\ obs = JoinedReply))
====
