---- MODULE FindingM6 ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANTS H, D, M, Mode
VARIABLES epoch, watermark, statuses, permits, emissions, attributed, cmd, g, obs, parity

Plant == Mode = "plant"
Unfenced == Mode = "unfenced"
Cap == H + 3
Slots == IF Unfenced THEN 1 ELSE IF Plant THEN Cap ELSE H
Statuses == {"fresh", "cancelled", "processed"}
Requests == {"begin", "cancel", "emit", "probe"}
Reset == [i \in 1..Slots |-> FALSE]
Init == /\ epoch = IF Unfenced THEN 1 ELSE H
        /\ watermark = IF Plant \/ Unfenced THEN 0 ELSE (H - 1) % M
        /\ statuses = [i \in 1..Slots |-> "fresh"]
        /\ permits = Reset
        /\ emissions = IF Plant THEN [i \in 1..Cap |-> 0] ELSE <<>>
        /\ attributed = <<>>
        /\ cmd = "init" /\ g = -1 /\ obs = "init" /\ parity = FALSE

Edge(kind, address, reply) == /\ cmd' = kind /\ g' = address /\ obs' = reply
                              /\ parity' = ~parity

\* Restricted logical command enumeration belongs to the harness. The modular
\* carrier never uses the harness epoch to decode a residue or update a slot.
LogicalAge(address) == epoch - 1 - address
ResidueAge(address) == (watermark + M - (address % M)) % M
Offer(kind, address) ==
    \/ /\ address < epoch /\ LogicalAge(address) < H + D
    \/ /\ Mode = "alias" /\ kind = "probe" /\ address = 0 /\ epoch = H + 2
Age(address) == IF Plant THEN LogicalAge(address) ELSE ResidueAge(address)
Enabled(kind, address) == Offer(kind, address) /\ Age(address) < H + D
Slot(address) == IF Plant THEN address + 1 ELSE Age(address) + 1

LiveReply(kind, status, permit) ==
    CASE kind = "begin" -> CASE status = "fresh" -> "first"
                               [] status = "processed" -> "duplicate"
                               [] OTHER -> "blockedCancelled"
      [] kind = "cancel" -> IF status = "processed" THEN "tooLate" ELSE "cancelled"
      [] kind = "emit" -> IF permit THEN "emitted" ELSE "noPermit"
      [] kind = "probe" -> "probeStatus " \o status

LiveRequest(kind, address) ==
    LET i == Slot(address)
        reply == LiveReply(kind, statuses[i], permits[i])
    IN /\ Edge(kind, address, reply)
       /\ statuses' = IF reply = "first" THEN [statuses EXCEPT ![i] = "processed"]
                     ELSE IF reply = "cancelled" THEN [statuses EXCEPT ![i] = "cancelled"]
                     ELSE statuses
       /\ permits' = IF reply = "first" THEN [permits EXCEPT ![i] = TRUE]
                    ELSE IF reply = "emitted" THEN [permits EXCEPT ![i] = FALSE]
                    ELSE permits
       /\ emissions' = IF Plant /\ reply = "emitted" THEN [emissions EXCEPT ![i] = @ + 1]
                      ELSE emissions
       /\ UNCHANGED <<epoch, watermark, attributed>>

StaleRequest(kind, address) ==
    /\ Edge(kind, address, IF kind = "probe" THEN "probeStatus none" ELSE "stale")
    /\ UNCHANGED <<epoch, watermark, statuses, permits, emissions, attributed>>

Request(kind, address) ==
    /\ ~Unfenced /\ Enabled(kind, address)
    /\ IF Age(address) < H THEN LiveRequest(kind, address) ELSE StaleRequest(kind, address)

Begin == \E address \in 0..(epoch + 1): Request("begin", address)
Cancel == \E address \in 0..(epoch + 1): Request("cancel", address)
Emit == \E address \in 0..(epoch + 1): Request("emit", address)
Probe == \E address \in 0..(epoch + 1): Request("probe", address)

Advance ==
    /\ epoch < Cap
    /\ Edge("advance", -1, "advanced") /\ epoch' = epoch + 1
    /\ watermark' = IF Plant \/ Unfenced THEN watermark ELSE (watermark + 1) % M
    /\ statuses' = IF Plant THEN statuses ELSE <<"fresh">> \o SubSeq(statuses, 1, Slots - 1)
    /\ permits' = IF Plant \/ Unfenced THEN permits ELSE <<FALSE>> \o SubSeq(permits, 1, Slots - 1)
    /\ UNCHANGED <<emissions, attributed>>

ResetWith(kind, address) ==
    /\ Edge(kind, address, "none") /\ permits' = Reset
    /\ UNCHANGED <<epoch, watermark, statuses, emissions, attributed>>

\* Even at the harness cap, advance is permitted by the actual interface:
\* only its ordinary successor is outside this bounded exploration.
Crash == /\ ~Unfenced
         /\ \/ ResetWith("advance", -1)
            \/ \E kind \in Requests, address \in 0..(epoch + 1):
                Enabled(kind, address) /\ ResetWith(kind, address)

\* Caller attribution is not checked against the live slot. It is never a
\* guard, and is not part of the normal plant/modular carrier.
BeginCurrent ==
    /\ Unfenced
    /\ Edge("beginCurrent", -1, IF statuses[1] = "fresh" THEN "first" ELSE "duplicate")
    /\ statuses' = <<"processed">>
    /\ permits' = IF statuses[1] = "fresh" THEN <<TRUE>> ELSE permits
    /\ UNCHANGED <<epoch, watermark, emissions, attributed>>

EmitClaimed ==
    /\ Unfenced
    /\ \E address \in 0..(epoch + 1):
        /\ Edge("emitClaimed", address, IF permits[1] THEN "emitted" ELSE "noPermit")
        /\ permits' = <<FALSE>>
        /\ attributed' = IF permits[1] THEN Append(attributed, address) ELSE attributed
    /\ UNCHANGED <<epoch, watermark, statuses, emissions>>

Next == Advance \/ Begin \/ Cancel \/ Emit \/ Probe \/ Crash \/ BeginCurrent \/ EmitClaimed

TypeOK ==
    /\ epoch \in (IF Unfenced THEN 1..Cap ELSE H..Cap)
    /\ watermark \in 0..(M - 1)
    /\ statuses \in [1..Slots -> Statuses]
    /\ permits \in [1..Slots -> BOOLEAN]
    /\ IF Plant THEN emissions \in [1..Cap -> 0..1] ELSE emissions = <<>>
    /\ IF Unfenced THEN Len(attributed) <= Cap /\
           (\A i \in 1..Len(attributed): attributed[i] \in 0..(Cap + 1))
       ELSE attributed = <<>>
    /\ cmd \in Requests \cup {"init", "advance", "beginCurrent", "emitClaimed"}
    /\ g \in -1..(epoch + 1) /\ parity \in BOOLEAN
    /\ obs \in {"init", "advanced", "first", "duplicate", "blockedCancelled", "cancelled",
                "tooLate", "emitted", "noPermit", "stale", "none", "probeStatus none",
                "probeStatus fresh", "probeStatus cancelled", "probeStatus processed"}

DepositSafety ==
    /\ IF Plant THEN
           /\ \A i \in (epoch + 1)..Cap: statuses[i] = "fresh" /\ ~permits[i] /\ emissions[i] = 0
           /\ \A i \in 1..Cap: (emissions[i] = 1 => statuses[i] = "processed" /\ ~permits[i])
       ELSE watermark = (epoch - 1) % M
    /\ \A i \in 1..Slots: permits[i] => statuses[i] = "processed"

\* Assert against actual logical offers, never against a decoded residue.
\* The undersized and unpromised variants deliberately omit this invariant.
LogicalEvidence ==
    cmd \in Requests =>
       /\ g < epoch /\ LogicalAge(g) < H + D
       /\ (LogicalAge(g) >= H /\ obs # "none") =>
            obs = (IF cmd = "probe" THEN "probeStatus none" ELSE "stale")
====
