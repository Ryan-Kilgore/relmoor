---------------------------- MODULE Recovery ----------------------------
EXTENDS Naturals, FiniteSets

W == {"A", "B"}
None == "none"
VARIABLES owner, generation, token, sent, pending, receipt, first, winner,
          done, cache, crashed, obs, applications, recipientFence
vars == <<owner, generation, token, sent, pending, receipt, first, winner,
          done, cache, crashed, obs, applications, recipientFence>>
Init == /\ owner = "A" /\ generation = 1
        /\ token = [w \in W |-> IF w = "A" THEN 1 ELSE 0]
        /\ sent = {} /\ pending = {} /\ receipt = {}
        /\ first = None /\ winner = None /\ done = FALSE
        /\ cache = TRUE /\ crashed = FALSE /\ obs = "claimA" /\ applications = 0
        /\ recipientFence = 1
Timeout == /\ ~done /\ generation = 1 /\ owner = "A"
           /\ owner' = None /\ generation' = 2 /\ obs' = "timeout"
           /\ UNCHANGED <<token, sent, pending, receipt, first, winner, done, cache, crashed, applications, recipientFence>>
Reclaim == /\ ~done /\ owner = None
           /\ owner' = "B" /\ token' = [token EXCEPT !["B"] = generation]
           /\ obs' = "reclaimB"
           /\ UNCHANGED <<generation, sent, pending, receipt, first, winner, done, cache, crashed, applications, recipientFence>>
Dispatch(w) == /\ ~done /\ owner = w /\ token[w] = generation /\ w \notin sent
               /\ sent' = sent \cup {w} /\ pending' = pending \cup {w}
               /\ obs' = IF w = "A" THEN "dispatchA" ELSE "dispatchB"
               /\ UNCHANGED <<owner, generation, token, receipt, first, winner, done, cache, crashed, applications, recipientFence>>
\* Timeout changes only local authority; the recipient must install its own fence.
InstallFence == /\ generation = 2 /\ recipientFence = 1
                /\ recipientFence' = 2 /\ obs' = "fenceInstalled"
                /\ UNCHANGED <<owner, generation, token, sent, pending, receipt, first, winner, done, cache, crashed, applications>>
Receive(w) == /\ w \in pending
              /\ pending' = pending \ {w}
              /\ IF token[w] < recipientFence
                    THEN /\ obs' = "recipientFenced" /\ UNCHANGED <<first, receipt, applications>>
                    ELSE /\ first' = IF first = None THEN w ELSE first
                         /\ applications' = IF first = None THEN applications + 1 ELSE applications
                         /\ receipt' = receipt \cup {w}
                         /\ obs' = IF first = None THEN "applied" ELSE "deduplicated"
              /\ UNCHANGED <<owner, generation, token, sent, winner, done, cache, crashed, recipientFence>>
Crash == /\ ~crashed /\ ~done /\ generation = 1
         /\ cache' = FALSE /\ crashed' = TRUE /\ receipt' = {}
         /\ obs' = "crashLostLocalReceipt"
         /\ UNCHANGED <<owner, generation, token, sent, pending, first, winner, done, applications, recipientFence>>
Settle(w) == /\ ~done /\ owner = w /\ token[w] = generation /\ w \in receipt
             /\ done' = TRUE /\ winner' = w /\ obs' = "settled"
             /\ UNCHANGED <<owner, generation, token, sent, pending, receipt, first, cache, crashed, applications, recipientFence>>
Reject(w, t) == /\ ~done /\ (w # owner \/ t # generation)
             /\ obs' = (CASE t < generation -> "staleRejected"
                          [] t > generation -> "futureRejected"
                          [] OTHER -> "otherRejected")
             /\ UNCHANGED <<owner, generation, token, sent, pending, receipt, first, winner, done, cache, crashed, applications, recipientFence>>
Next == Timeout \/ Reclaim \/ InstallFence \/ Crash \/
        (\E w \in W: Dispatch(w) \/ Receive(w) \/ Settle(w) \/ (\E t \in 1..2: Reject(w,t)))
Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Timeout) /\ WF_vars(Reclaim)
                 /\ \A w \in W: WF_vars(Dispatch(w)) /\ WF_vars(Receive(w)) /\ WF_vars(Settle(w))
EventuallySettled == <>done
AtMostOneApplication == /\ applications <= 1
                        /\ (applications = 0) = (first = None)
SettlementHasApplication == done => first \in W /\ winner \in W
NoPrematureStop == ~done => winner = None
WitnessSplit == ~(done /\ first = "A" /\ winner = "B" /\ "A" \notin receipt)
NeverRecipientFenced == obs # "recipientFenced"
NeverOldEffectWithoutFence ==
    ~(generation = 2 /\ recipientFence = 1 /\ obs = "applied" /\ first = "A")
=============================================================================
