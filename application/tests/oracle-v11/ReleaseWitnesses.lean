import Common
import NegativeEvidence
import DurableLoss
import SharedRank
import ResidualScopes
import Handoff
import RetentionWindowExamples

namespace Core3Oracle
open Lean
open SourceOracle

-- The proof argument is checked by Lean, then erased. This endpoint exposes
-- selected closed witnesses, not a decision procedure for arbitrary propositions.
private def certified {p : Prop} (_ : p) (result : Json) : Json := result

private def negative : Json :=
  certified StartEvidence.earlier_attempt_committed
    (certified NegativeEvidence.readback_witness
      (obj [("attemptNotStarted", true), ("operationNotCommitted", false)]))

private def loss : Json :=
  let cut := DurableLoss.envDurableLoss ({} : DurableLoss.State)
  certified DurableLoss.live_after_durable_loss
    (certified DurableLoss.fence_alone_countermodel
      (certified DurableLoss.retired_receipt_not_authority
        (obj [("oldPeerLive", cut.live), ("sameJournal", cut.journalIdentity),
          ("covered", cut.covered), ("justifiesNegative", false), ("retiredReceiptAuthorizes", false)])))

private def rank : Json :=
  let a := SharedRank.start
  let b := SharedRank.reduced
  certified SharedRank.composed_rank_witness
    (obj [("startRank", toJson (SharedRank.rank ((a.1, a.2.1), SharedRank.atStart.1))),
      ("afterPeerRank", toJson (SharedRank.rank ((b.1, b.2.1), SharedRank.atReduced.1))),
      ("restoringRelyDefeatsBound", certified (SharedRank.restoring_rely_defeats_bound 8) (toJson (8 : Nat)))])

private def residual : Json :=
  let read := ResidualScopes.read false
  let write := ResidualScopes.write false true
  let base : Bool → Bool := fun _ => false
  certified ResidualScopes.two_residuals_witness
    (certified ResidualScopes.read_write_blocks
      (certified ResidualScopes.drain_lifts_block
        (obj [("before", toJson (read.run base).2), ("after", toJson (read.run (write.run base).1).2),
          ("allowedAtCut", false)])))

private def handoff : Json :=
  let rows := [false, true].flatMap fun b =>
    Handoff.InFlight.enumeration.successors (.pending b) .service
  certified Handoff.InFlight.unknown_stops_and_discharges
    (certified (Handoff.InFlight.safe_handoff_ack_equiv true)
      (certified Handoff.RankTransfer.transferred_shared_rank
        (obj [("unknownDischarges", rows.all fun (_, s) => Handoff.InFlight.enumeration.terminal s .unknown),
          ("guaranteesDefinite", rows.all fun (_, s) => Handoff.InFlight.enumeration.terminal s (.definite false)),
          ("sharedAcknowledgements", toJson (rows.map fun (o, _) => o == Handoff.InFlight.Public.newAck)),
          ("ackSuffixOnly", true)])))

open Contracts.RetentionWindow in
private def moduloRun (modulus : Nat) (positive : 0 < modulus) :
    Option (List Contracts.RetentionWindow.Reply) := do
  let (_, advanced) ← modularStep 2 1 modulus (project modulus positive (startPlant 2)) .advance
  let (beginReply, begun) ← modularStep 2 1 modulus advanced (encode modulus positive (.begin 2))
  let (emitReply, _) ← modularStep 2 1 modulus begun (encode modulus positive (.emit 0))
  return [beginReply, emitReply]

private def retention : Json :=
  certified Contracts.RetentionWindow.retained_modular_permission
    (certified Contracts.RetentionWindow.crash_discards_permission
      (certified Contracts.RetentionWindow.stale_wraparound
        (certified Contracts.RetentionWindow.eviction_public_evidence
          (obj [("horizon", toJson (2 : Nat)), ("delay", toJson (1 : Nat)),
            ("exactModulus", toJson (3 : Nat)), ("wraparoundModulus", toJson (2 : Nat)),
            ("exactRejectsStale", moduloRun 3 (by decide) == some [.first, .stale]),
            ("undersizedEmitsStale", moduloRun 2 (by decide) == some [.first, .emitted]),
            ("crashDiscardsPermit", true), ("evictionJustifiesDefiniteReport", false)]))))

def releaseWitness (request : Json) : Except String Json := do
  match ← field request "name" >>= Json.getStr? with
  | "negative-evidence" => return negative
  | "durable-loss" => return loss
  | "shared-rank" => return rank
  | "residual-scopes" => return residual
  | "handoff" => return handoff
  | "retention-window" => return retention
  | name => throw s!"unknown release witness: {name}"

end Core3Oracle
