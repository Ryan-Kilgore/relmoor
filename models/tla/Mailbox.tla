---------------------------- MODULE Mailbox ----------------------------
EXTENDS Naturals, Sequences, FiniteSets

VARIABLES q, processed, withdrawn, accepted, cache, obs
vars == <<q, processed, withdrawn, accepted, cache, obs>>
Work == [kind |-> "work", id |-> 0]
Cancel == [kind |-> "cancel", id |-> 0]
Items == {Work, Cancel}
InQ(x) == \E i \in 1..Len(q): q[i] = x
Count(k) == Cardinality({i \in 1..Len(q): q[i].kind = k})
RemoveWork(s) == IF Len(s) = 0 THEN <<>>
                 ELSE IF Head(s) = Work THEN Tail(s)
                 ELSE IF Len(s) = 2 THEN
                   IF s[2] = Work THEN <<Head(s)>> ELSE s
                 ELSE s
Init == /\ q = <<>> /\ processed = {} /\ withdrawn = {}
        /\ accepted = FALSE /\ cache = FALSE /\ obs = "init"
Arrive(x) ==
  LET ok == IF x.kind = "work"
            THEN Len(q) < 2 /\ Count("work") < 1 /\ ~InQ(Work)
                 /\ 0 \notin processed \cup withdrawn
            ELSE Len(q) < 2 /\ Count("cancel") < 1
  IN /\ q' = IF ok THEN Append(q, x) ELSE q
     /\ accepted' = (accepted \/ (ok /\ x = Work))
     /\ obs' = IF ok THEN (IF x = Work THEN "workAccepted" ELSE "cancelAccepted")
                       ELSE (IF x = Work THEN "workRefused" ELSE "cancelRefused")
     /\ cache' = TRUE /\ UNCHANGED <<processed, withdrawn>>
Withdraw ==
  LET ok == InQ(Work) /\ 0 \notin processed \cup withdrawn
  IN /\ q' = IF ok THEN RemoveWork(q) ELSE q
     /\ withdrawn' = IF ok THEN withdrawn \cup {0} ELSE withdrawn
     /\ obs' = IF ok THEN "withdrawTrue" ELSE "withdrawFalse"
     /\ cache' = TRUE /\ UNCHANGED <<processed, accepted>>
Service ==
  IF Len(q) = 0 THEN
    /\ obs' = "empty" /\ cache' = TRUE /\ UNCHANGED <<q, processed, withdrawn, accepted>>
  ELSE LET h == Head(q) tail == Tail(q)
           hasWork == \E i \in 1..Len(tail): tail[i] = Work
           cancelOK == h = Cancel /\ hasWork /\ 0 \notin processed \cup withdrawn
       IN /\ q' = IF cancelOK THEN RemoveWork(tail) ELSE tail
          /\ processed' = IF h = Work /\ 0 \notin withdrawn THEN processed \cup {0} ELSE processed
          /\ withdrawn' = IF cancelOK THEN withdrawn \cup {0} ELSE withdrawn
          /\ obs' = IF h = Work THEN "processed" ELSE IF cancelOK THEN "cancelWithdrawn" ELSE "tooLate"
          /\ cache' = TRUE /\ UNCHANGED accepted
Crash == /\ cache' = FALSE /\ obs' = "crash"
         /\ UNCHANGED <<q, processed, withdrawn, accepted>>
Defer == /\ obs' = "deferred" /\ cache' = TRUE /\ UNCHANGED <<q, processed, withdrawn, accepted>>
Next == (\E x \in Items: Arrive(x)) \/ Withdraw \/ Service \/ Crash \/ Defer
Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ WF_vars(Service)
EventuallyResolved == accepted ~> (0 \in processed \cup withdrawn)
Capacity == /\ Len(q) <= 2 /\ Count("work") <= 1 /\ Count("cancel") <= 1
DurableAcceptance == accepted => InQ(Work) \/ 0 \in processed \cup withdrawn
Exclusive == processed \cap withdrawn = {}
NeverWorkFirst == ~(q = <<Work, Cancel>>)
=============================================================================
