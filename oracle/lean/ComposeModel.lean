import Common
import CompositionalCert

namespace Core3Oracle

open Lean SourceOracle

private abbrev ComposeState := Bool × Bool × Bool
private abbrev ComposeCommand := Unit ⊕ Unit
private abbrev ComposeObservation := Bool ⊕ Bool

private def encodeComposeState (s : ComposeState) : Json :=
  obj [("gate", Json.bool s.1), ("leftDone", Json.bool s.2.1),
    ("rightDone", Json.bool s.2.2)]

private def decodeBool : Json → Except String Bool
  | .bool b => pure b
  | _ => throw "expected a boolean"

private def decodeComposeState (j : Json) : Except String ComposeState := do
  let gate ← decodeBool (← field j "gate")
  let left ← decodeBool (← field j "leftDone")
  let right ← decodeBool (← field j "rightDone")
  pure (gate, left, right)

private def encodeComposeCommand : ComposeCommand → Json
  | .inl _ => Json.str "left"
  | .inr _ => Json.str "right"

private def decodeComposeCommand : Json → Except String ComposeCommand
  | .str "left" => pure (.inl ())
  | .str "right" => pure (.inr ())
  | _ => throw "expected command left or right"

private def encodeComposeObservation : ComposeObservation → Json
  | .inl b => obj [("side", Json.str "left"), ("supplied", Json.bool b)]
  | .inr b => obj [("side", Json.str "right"), ("supplied", Json.bool b)]

private def decodeComposeReport : Json → Except String String
  | .str "leftDone" => pure "leftDone"
  | .str "rightDone" => pure "rightDone"
  | .str "bothDone" => pure "bothDone"
  | _ => throw "expected report leftDone, rightDone, or bothDone"

-- These are endpoint predicates supplied by the adapter, not source diagnoses.
private def composeEndpoint (s : ComposeState) (report : String) : Bool :=
  match report with
  | "leftDone" => s.2.1
  | "rightDone" => s.2.2
  | "bothDone" => s.2.1 && s.2.2
  | _ => false

private def composeTable : TermEnum ComposeState ComposeCommand ComposeObservation String :=
  sharedComposeTermEnum (NonUnitCompositional.enumeration false)
    (NonUnitCompositional.enumeration true) composeEndpoint
private def composeFacts (config : Json) : Json :=
  let e := NonUnitCompositional.enumeration false
  let ctl := NonUnitCompositional.ctl
  let cert := NonUnitCompositional.cert
  let rely := NonUnitCompositional.rely
  let safeLeft := certifyLocalSafe e ctl cert rely
  let safeRight := certifyLocalSafe (NonUnitCompositional.enumeration true) ctl cert rely
  let obligation := certifyLocalObligation e ctl cert rely
    NonUnitCompositional.dischargedB NonUnitCompositional.supplyB NonUnitCompositional.rank
  let deferralAsSupply := certifyLocalObligation e ctl cert rely
    NonUnitCompositional.dischargedB (fun _ _ _ _ => true) NonUnitCompositional.rank
  let initialLeft := composeTable.successors (false, false, false) (.inl ())
  let afterLeftRight := composeTable.successors (true, true, false) (.inr ())
  let initialRight := composeTable.successors (false, false, false) (.inr ())
  let encodeRow (row : List (ComposeObservation × ComposeState)) :=
    arr (row.map fun (o, s) => obj [("observation", encodeComposeObservation o),
      ("successor", encodeComposeState s)])
  let incomplete := certifyLocalSafe e ctl [((false, false), ())] rely
  obj [("leftSafety", Json.bool safeLeft), ("rightSafety", Json.bool safeRight),
    ("leftObligation", Json.bool obligation),
    ("deferralAsSupplyObligation", Json.bool deferralAsSupply),
    ("incompleteLeftSafety", Json.bool incomplete),
    ("certificateSize", toJson cert.length),
    ("initialLeftRow", encodeRow initialLeft),
    ("initialRightRow", encodeRow initialRight),
    ("rightRowAfterLeftSupply", encodeRow afterLeftRight),
    ("supplyMapping", Json.str "A left supply is an addressed left observation with supplied=true; right progress and deferrals do not supply the left obligation."),
    ("terminalMapping", Json.str "The source has no terminal diagnosis. leftDone, rightDone and bothDone are adapter-defined endpoint bit queries, not liveness assertions."),
    ("schedulerProjection", Json.str "unit"),
    ("stateFormat", Json.str "{gate: bool, leftDone: bool, rightDone: bool}"),
    ("commandFormat", Json.str "left | right"),
    ("observationFormat", Json.str "{side: left | right, supplied: bool}"),
    ("reportFormat", Json.str "leftDone | rightDone | bothDone"),
    ("configuration", config)]
/-- The two addressed commands expose all physical rows; scheduling is external. -/
def composeModel (name : String) (config : Json) : Except String Model := do
  if name != "compositional-cert" then
    throw s!"unsupported composition model: {name}"
  match config with
  | .obj _ => pure ()
  | _ => throw "compositional-cert configuration must be an object"
  let model := fromEnum composeTable (false, false, false)
    [Sum.inl (), Sum.inr ()] encodeComposeState decodeComposeState
    encodeComposeCommand decodeComposeCommand encodeComposeObservation
    (fun _ => Json.str "unit") decodeComposeReport
  pure { model with facts := composeFacts config }

end Core3Oracle
