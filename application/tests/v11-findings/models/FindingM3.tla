----------------------------- MODULE FindingM3 -----------------------------
EXTENDS Integers

CONSTANT Restores
VARIABLES gate, leftDone, peerBit, leftMem, peerMem, phase, leftSupplies,
          cmd, obs, parity

Init == /\ gate = TRUE
        /\ leftDone = FALSE /\ peerBit = FALSE
        /\ leftMem = FALSE /\ peerMem = FALSE
        /\ phase = "right" /\ leftSupplies = 0
        /\ cmd = "initial" /\ obs = "initial" /\ parity = FALSE

\* An addressed offer does not choose the environment's reply. The monitor
\* saturates at eight without removing any of the physical reply alternatives.
Bump == IF leftSupplies < 8 THEN leftSupplies + 1 ELSE leftSupplies

Edge(port, reply) == /\ cmd' = port /\ obs' = reply /\ parity' = ~parity

RightDefer == /\ phase = "right"
              /\ peerMem' = FALSE
              /\ UNCHANGED <<gate, leftDone, peerBit, leftMem, phase, leftSupplies>>
              /\ Edge("right", "deferred")

RightDeliver == /\ phase = "right"
                /\ gate' = Restores /\ peerBit' = ~peerBit
                /\ peerMem' = TRUE /\ phase' = "left"
                /\ UNCHANGED <<leftDone, leftMem, leftSupplies>>
                /\ Edge("right", "delivered")

LeftDefer == /\ phase = "left"
             /\ UNCHANGED <<gate, leftDone, peerBit, leftMem, peerMem, phase, leftSupplies>>
             /\ Edge("left", "deferred")

LeftPrepare == /\ phase = "left" /\ ~leftDone /\ gate
               /\ gate' = FALSE /\ phase' = "right" /\ leftSupplies' = Bump
               /\ UNCHANGED <<leftDone, peerBit, leftMem, peerMem>>
               /\ Edge("left", "prepared")

LeftFinish == /\ phase = "left" /\ ~leftDone /\ ~gate
              /\ leftDone' = TRUE /\ leftMem' = TRUE /\ phase' = "stop"
              /\ leftSupplies' = Bump
              /\ UNCHANGED <<gate, peerBit, peerMem>>
              /\ Edge("left", "finished")

Next == RightDefer \/ RightDeliver \/ LeftDefer \/ LeftPrepare \/ LeftFinish

TypeOK == /\ gate \in BOOLEAN /\ leftDone \in BOOLEAN /\ peerBit \in BOOLEAN
          /\ leftMem \in BOOLEAN /\ peerMem \in BOOLEAN
          /\ phase \in {"right", "left", "stop"} /\ leftSupplies \in 0..8
          /\ cmd \in {"initial", "right", "left"}
          /\ obs \in {"initial", "deferred", "delivered", "prepared", "finished"}
          /\ parity \in BOOLEAN

TruthfulStop == /\ (phase = "stop") = leftDone
                /\ leftMem = leftDone
Rank == IF leftDone THEN 0 ELSE IF gate THEN 2 ELSE 1
StableRankBound == leftDone \/ leftSupplies + Rank <= 2
=============================================================================
