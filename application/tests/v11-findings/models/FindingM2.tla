--------------------------- MODULE FindingM2 ---------------------------
CONSTANT Atomic
VARIABLES plant, obs, command, parity, permitted

InitialPlant == [replacement |-> FALSE, journalIdentity |-> TRUE,
                 covered |-> TRUE, record |-> FALSE, localMemo |-> TRUE,
                 live |-> TRUE, liveAtCut |-> TRUE, fenced |-> FALSE,
                 committed |-> FALSE, pending |-> TRUE]

Authorized(p, generation) == p.replacement /\ generation = "current"
Permissions(p) == [retired |-> Authorized(p, "retired"),
                   current |-> Authorized(p, "current")]
Journal(p) == <<"journal", p.journalIdentity, p.covered, p.record, ~p.liveAtCut>>

Init == /\ plant = InitialPlant
        /\ obs = <<"init">>
        /\ command = "Init"
        /\ parity = FALSE
        /\ permitted = Permissions(InitialPlant)

\* The last command, actual reply and parity distinguish pairs in strict DOT.
\* None of them participates in any plant guard or endpoint projection.
Edge(a, o, p) == /\ plant' = p
                 /\ command' = a
                 /\ obs' = o
                 /\ parity' = ~parity
                 /\ permitted' = Permissions(p)

Idle == /\ TRUE
        /\ Edge("Idle", <<"quiet">>, plant)
Commit == /\ plant.live /\ ~plant.fenced /\ ~plant.committed
          /\ Edge("Commit", <<"quiet">>,
                  [plant EXCEPT !.committed = TRUE,
                                !.record = @ \/ (Atomic /\ ~plant.replacement)])
Append == /\ plant.committed /\ ~plant.replacement
          /\ Edge("Append", <<"quiet">>, [plant EXCEPT !.record = TRUE])
Replace == /\ ~plant.replacement
           /\ Edge("Replace", <<"cut">>,
                   [plant EXCEPT !.replacement = TRUE, !.liveAtCut = plant.live])
Truncate == /\ ~plant.replacement
            /\ Edge("Truncate", <<"cut">>,
                    [plant EXCEPT !.replacement = TRUE, !.liveAtCut = plant.live,
                                  !.covered = FALSE, !.record = FALSE])
Loss == /\ ~plant.replacement
        /\ Edge("Loss", <<"cut">>,
                [plant EXCEPT !.replacement = TRUE, !.liveAtCut = plant.live,
                              !.journalIdentity = FALSE, !.covered = FALSE,
                              !.record = FALSE, !.localMemo = FALSE])
Fence == /\ TRUE
         /\ Edge("Fence", <<"fenced">>, [plant EXCEPT !.fenced = TRUE])
Drain == /\ plant.fenced
         /\ Edge("Drain", <<"drained">>, [plant EXCEPT !.live = FALSE])
Join == /\ plant.fenced /\ ~plant.live
        /\ Edge("Join", <<"joined", plant.committed>>, plant)
Inspect == /\ plant.replacement
           /\ Edge("Inspect", Journal(plant), plant)
ReceiptRetired == /\ plant.replacement /\ ~plant.live /\ plant.committed
                  /\ Edge("ReceiptRetired", <<"receipt", "retired">>, plant)
ReceiptCurrent == /\ plant.replacement /\ ~plant.live
                  /\ Edge("ReceiptCurrent", <<"receipt", "current">>, plant)

\* Raw command rows are distinct from permission. Retired is not ready even
\* though its raw submission has a genuine rejection row.
RedeemRetired == /\ TRUE
                 /\ Edge("RedeemRetired", <<"rejected">>, plant)
RedeemCurrent == /\ Authorized(plant, "current")
                 /\ Edge("RedeemCurrent", <<"accepted">>, [plant EXCEPT !.pending = FALSE])

Next == \/ Idle \/ Commit \/ Append \/ Replace \/ Truncate \/ Loss
        \/ Fence \/ Drain \/ Join \/ Inspect \/ ReceiptRetired \/ ReceiptCurrent
        \/ RedeemRetired \/ RedeemCurrent

StructureSafety ==
    /\ permitted = Permissions(plant)
    /\ (plant.record => plant.committed)
    /\ (~plant.live => plant.fenced)
    /\ (~plant.replacement => plant.liveAtCut /\ plant.journalIdentity /\ plant.covered)
    /\ (plant.replacement /\ ~plant.liveAtCut => ~plant.live)
    /\ (~plant.journalIdentity => ~plant.covered /\ ~plant.record /\ ~plant.localMemo)
    /\ (~plant.pending => plant.replacement)
    /\ (command = "Join" => plant.fenced /\ ~plant.live /\ obs = <<"joined", plant.committed>>)
    /\ (command = "Inspect" => plant.replacement /\ obs = Journal(plant))
    /\ (command = "ReceiptRetired" => plant.replacement /\ ~plant.live /\ plant.committed)
    /\ (command = "RedeemRetired" => ~permitted.retired /\ obs = <<"rejected">>)
    /\ (command = "RedeemCurrent" => permitted.current /\ ~plant.pending /\ obs = <<"accepted">>)

\* The split variant omits this invariant and must reach the violating cut.
AtomicJournal == plant.journalIdentity /\ plant.covered /\
                 (~plant.replacement \/ ~plant.liveAtCut) /\ plant.committed => plant.record
=============================================================================
