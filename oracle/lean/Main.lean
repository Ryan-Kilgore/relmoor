import LocalModels
import RemoteModels
import ComposeModel

namespace Core3Oracle
open Lean

private def protocol := "core3-oracle/v1"

private def makeModel (name : String) : Json → Except String Model :=
  match name with
  | "fence-tags" | "retention" | "mailbox" | "mailbox-durable" => localModel name
  | "remote-delegation" | "durable-in-flight" | "split-winner" => remoteModel name
  | "compositional-cert" => composeModel name
  | _ => fun _ => .error s!"unknown model: {name}"

private def ready (row : Bool × List Outcome) : Bool :=
  SourceOracle.readyTest row.1 row.2

private def encodeOutcome (o : Outcome) : Json := obj [
  ("observation", o.observation), ("successor", o.successor),
  ("publicObservation", o.publicObservation)]

private structure TraceStep where
  command : Json
  observation : Json
  successor : Json

private def decodeTraceStep (j : Json) : Except String TraceStep := do
  return ⟨← field j "command", ← field j "observation", ← field j "successor"⟩

private def validate (model : Model) (s : Json) (steps : List TraceStep)
    (index : Nat := 0) (allReady : Bool := true) : Except String Json := do
  match steps with
  | [] => return obj [("valid", allReady), ("physical", true), ("ready", allReady), ("endpoint", s)]
  | step :: rest =>
    let row ← model.row s step.command
    if let some edge := row.2.find? (fun o => o.observation == step.observation && o.successor == step.successor) then
      validate model edge.successor rest (index + 1) (allReady && ready row)
    else
      return obj [("valid", false), ("physical", false), ("ready", allReady && ready row), ("at", index)]

private structure PublicStep where
  command : Json
  publicObservation : Json

private def decodePublicStep (j : Json) : Except String PublicStep := do
  return ⟨← field j "command", ← field j "publicObservation"⟩

private def belief (model : Model) (states : List Json) (steps : List PublicStep)
    (allReady : Bool := true) : Except String (List Json × Bool) := do
  match steps with
  | [] => return (states, allReady)
  | step :: rest =>
    if states.isEmpty then return ([], false)
    let rows ← states.mapM (model.row · step.command)
    let next := rows.flatMap fun (_, outcomes) =>
      outcomes.filterMap fun o =>
        if o.publicObservation == step.publicObservation then some o.successor else none
    belief model next.eraseDups rest (allReady && rows.all ready)

private def query (request : Json) : Except String Json := do
  unless (← field request "protocol" >>= Json.getStr?) == protocol do
    throw "unsupported protocol"
  let name ← field request "model" >>= Json.getStr?
  let config ← field request "config"
  let _ ← config.getObj?
  let model ← makeModel name config
  let op ← field request "op" >>= Json.getStr?
  match op with
  | "info" => return obj [("model", name), ("initial", model.initial),
      ("config", config), ("commands", arr model.commands), ("facts", model.facts)]
  | "permitted" =>
    let s ← field request "state"
    let commands ← model.commands.filterM fun a => Prod.fst <$> model.row s a
    return obj [("commands", arr commands)]
  | "successors" =>
    let row ← model.row (← field request "state") (← field request "command")
    return obj [("permitted", row.1), ("ready", ready row), ("pairs", arr (row.2.map encodeOutcome))]
  | "trace" => validate model model.initial (← field request "steps" >>= listOf decodeTraceStep)
  | "belief" | "stop" =>
    let steps ← field request "steps" >>= listOf decodePublicStep
    let (states, allReady) ← belief model [model.initial] steps
    let result : List (String × Json) := [("compatible", !states.isEmpty), ("ready", allReady), ("belief", arr states)]
    if op == "stop" then
      let report ← field request "report"
      let _ ← model.terminal model.initial report
      let supported ← states.allM (model.terminal · report)
      return obj (("justified", Json.bool (!states.isEmpty && supported)) :: result)
    return obj result
  | op => throw s!"unknown operation: {op}"

def respond (line : String) : String :=
  (obj (("protocol", protocol) :: (match Json.parse line >>= query with
    | .ok result => [("ok", true), ("result", result)]
    | .error reason => [("ok", false), ("error", reason)]))).compress

end Core3Oracle

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (Core3Oracle.respond line)
    output.flush
