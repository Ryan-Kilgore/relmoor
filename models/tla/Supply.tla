----------------------------- MODULE Supply -----------------------------
VARIABLES gate, leftDone, rightDone, tick, obs
vars == <<gate, leftDone, rightDone, tick, obs>>
Init == /\ gate = FALSE /\ leftDone = FALSE /\ rightDone = FALSE
        /\ tick = FALSE /\ obs = "init"
LeftSupply == /\ ~leftDone /\ gate' = TRUE /\ leftDone' = TRUE
              /\ obs' = "leftSupplied" /\ UNCHANGED <<rightDone, tick>>
RightSupply == /\ gate /\ ~rightDone /\ rightDone' = TRUE /\ gate' = FALSE
               /\ obs' = "rightSupplied" /\ UNCHANGED <<leftDone, tick>>
LeftDefer == /\ obs' = "leftDeferred" /\ UNCHANGED <<gate, leftDone, rightDone, tick>>
RightDefer == /\ obs' = "rightDeferred" /\ UNCHANGED <<gate, leftDone, rightDone, tick>>
\* Runtime-only peer activity: a real state-changing edge, not addressed supply.
RightTick == /\ tick' = ~tick /\ obs' = "rightActivity"
             /\ UNCHANGED <<gate, leftDone, rightDone>>
Next == LeftSupply \/ RightSupply \/ LeftDefer \/ RightDefer \/ RightTick
Spec == Init /\ [][Next]_vars
UnfairSpec == Spec /\ WF_vars(RightTick)
FairSpec == UnfairSpec /\ WF_vars(LeftSupply) /\ WF_vars(RightSupply)
BothEventually == <> (leftDone /\ rightDone)
LeftEventually == <>leftDone
SupplyOrder == rightDone => leftDone /\ ~gate
NoPeerSupply == ~leftDone => ~gate
=============================================================================
