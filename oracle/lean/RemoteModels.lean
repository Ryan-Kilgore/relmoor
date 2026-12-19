import Common
import PublicEvidence
import SplitWinnerRefinement

namespace Core3Oracle
open Lean
open SourceOracle

private def nat (j : Json) : Except String Nat := j.getNat?
private def bool (j : Json) : Except String Bool := j.getBool?
private def str (j : Json) : Except String String := j.getStr?
private def num (n : Nat) : Json := toJson n
private def jb (b : Bool) : Json := toJson b
private def tag (s : String) : Json := Json.str s
private def getNat (j : Json) (k : String) : Except String Nat := field j k >>= nat
private def getBool (j : Json) (k : String) : Except String Bool := field j k >>= bool
private def getOptNat (j : Json) (k : String) : Except String (Option Nat) := field j k >>= optionOf nat
private def optNat := encodeOption num

private def encRecipient (r : RemoteDelegation.Recipient) : Json := obj [
  ("revoked", jb r.revoked), ("joined", jb r.joined),
  ("committedKeys", arr (r.committedKeys.map num)), ("dup", jb r.dup), ("orphan", jb r.orphan)]
private def decRecipient (j : Json) : Except String RemoteDelegation.Recipient := do
  let revoked ← getBool j "revoked"
  let joined ← getBool j "joined"
  let committedKeys ← field j "committedKeys" >>= listOf nat
  let dup ← getBool j "dup"
  let orphan ← getBool j "orphan"
  pure { revoked, joined, committedKeys, dup, orphan }
private def encReport : RemoteDelegation.Report → Json
  | .committed => tag "committed"
  | .notCommitted => tag "notCommitted"
private def decReport (j : Json) : Except String RemoteDelegation.Report := do
  match ← str j with
  | "committed" => pure .committed
  | "notCommitted" => pure .notCommitted
  | _ => throw "unknown report"
private def encLocalReply : RemoteDelegation.LocalReply → Json
  | .sent => tag "sent" | .revoked => tag "revoked"
  | .received => tag "received" | .rejected => tag "rejected"
private def encRecipientReply : RemoteDelegation.RecipientReply → Json
  | .waiting => tag "waiting" | .fenced => tag "fenced" | .completed => tag "completed"
  | .joined d => obj [("tag", tag "joined"), ("report", encReport d)]
private def addressed (role : String) (reply : Json) : Json := obj [("role", tag role), ("reply", reply)]
private def command (role : String) (action : Json) : Json :=
  obj [("role", tag role), ("command", action)]
private def encPublic : RemoteDelegation.Public → Json
  | .quiet => tag "quiet"
  | .localReply r => addressed "local" (encLocalReply r)
  | .joined d => obj [("tag", tag "joined"), ("report", encReport d)]
private def encRemoteObs : RemoteDelegation.Obs → Json
  | none => tag "crash"
  | some (.inl r) => addressed "local" (encLocalReply r)
  | some (.inr r) => addressed "recipient" (encRecipientReply r)
private def encVol : RemoteDelegation.Vol → Json
  | .idle => tag "idle"
  | .pending k => obj [("tag", tag "pending"), ("key", num k)]
  | .receipt k => obj [("tag", tag "receipt"), ("key", num k)]
private def decVol (j : Json) : Except String RemoteDelegation.Vol := do
  if j == tag "idle" then return .idle
  let t ← field j "tag" >>= str
  let k ← getNat j "key"
  match t with
  | "pending" => pure (.pending k) | "receipt" => pure (.receipt k)
  | _ => throw "unknown wire tag"
private def encRemoteState (s : RemoteDelegation.State) : Json := obj [
  ("local", obj [("active", optNat s.1.1.active), ("revoked", jb s.1.1.revoked),
    ("recorded", optNat s.1.1.recorded)]),
  ("recipient", encRecipient s.1.2), ("wire", encVol s.2)]
private def decRemoteState (j : Json) : Except String RemoteDelegation.State := do
  let l ← field j "local"
  let active ← getOptNat l "active"
  let revoked ← getBool l "revoked"
  let recorded ← getOptNat l "recorded"
  let r ← field j "recipient" >>= decRecipient
  let v ← field j "wire" >>= decVol
  pure (({ active, revoked, recorded }, r), v)
private def encRemoteCmd : RemoteDelegation.Cmd → Json
  | .inl (.dispatch k) => obj [("role", tag "local"), ("command", tag "dispatch"), ("key", num k)]
  | .inl .revoke => command "local" (tag "revoke")
  | .inl .localReceipt => command "local" (tag "localReceipt")
  | .inr _ => command "recipient" (tag "poll")
private def boundedKey (bound : Nat) (j : Json) : Except String Nat := do
  let k ← getNat j "key"
  if k < bound then pure k else throw "key outside configured keys bound"
private def decRemoteCmd (bound : Nat) (j : Json) : Except String RemoteDelegation.Cmd := do
  match (← field j "role" >>= str), (← field j "command" >>= str) with
  | "local", "dispatch" => return .inl (.dispatch (← boundedKey bound j))
  | "local", "revoke" => pure (.inl .revoke)
  | "local", "localReceipt" => pure (.inl .localReceipt)
  | "recipient", "poll" => pure (.inr ())
  | _, _ => throw "unknown remote command"

private def encDurableState (s : DurableInFlight.State) : Json := obj [
  ("launched", jb s.1.launched), ("recipientQueue", optNat s.1.recipientQueue),
  ("recipient", encRecipient s.1.recipient), ("localVol", optNat s.2)]
private def decDurableState (j : Json) : Except String DurableInFlight.State := do
  let launched ← getBool j "launched"
  let recipientQueue ← getOptNat j "recipientQueue"
  let recipient ← field j "recipient" >>= decRecipient
  let localVol ← getOptNat j "localVol"
  pure ({ launched, recipientQueue, recipient }, localVol)
private def encDurableCmd : DurableInFlight.Cmd → Json
  | .inl k => obj [("role", tag "local"), ("command", tag "dispatch"), ("key", num k)]
  | .inr _ => command "recipient" (tag "poll")
private def decDurableCmd (bound : Nat) (j : Json) : Except String DurableInFlight.Cmd := do
  match (← field j "role" >>= str), (← field j "command" >>= str) with
  | "local", "dispatch" => pure (.inl (← boundedKey bound j))
  | "recipient", "poll" => pure (.inr ())
  | _, _ => throw "unknown durable in-flight command"
private def encDurableObs : DurableInFlight.Obs → Json
  | none => tag "crash"
  | some (.inl _) => addressed "local" (tag "sent")
  | some (.inr r) => addressed "recipient" (encRecipientReply r)

private def encLedger (d : SplitWinnerRefinement.Ledger) : Json := obj [
  ("parentBudget", num d.parentBudget), ("c1Budget", num d.c1Budget), ("c2Budget", num d.c2Budget),
  ("recipient", encRecipient d.recipient), ("winner", encodeOption jb d.winner)]
private def decLedger (j : Json) : Except String SplitWinnerRefinement.Ledger := do
  let parentBudget ← getNat j "parentBudget"
  let c1Budget ← getNat j "c1Budget"
  let c2Budget ← getNat j "c2Budget"
  let recipient ← field j "recipient" >>= decRecipient
  let winner ← field j "winner" >>= optionOf bool
  pure { parentBudget, c1Budget, c2Budget, recipient, winner }
private def encSplitWire (v : SplitWinnerRefinement.Vol) : Json := encodeOption
  (fun p => obj [("child", jb p.1), ("key", num p.2)]) v
private def decSplitWire (j : Json) : Except String SplitWinnerRefinement.Vol := optionOf (fun v => do
  pure (← getBool v "child", ← getNat v "key")) j
private def encSplitState (s : SplitWinnerRefinement.State) : Json := obj [
  ("ledger", encLedger s.1.1), ("child1Done", jb s.1.2.1), ("child2Done", jb s.1.2.2),
  ("wire", encSplitWire s.2)]
private def decSplitState (j : Json) : Except String SplitWinnerRefinement.State := do
  let ledger ← field j "ledger" >>= decLedger
  let c1 ← getBool j "child1Done"
  let c2 ← getBool j "child2Done"
  let wire ← field j "wire" >>= decSplitWire
  pure ((ledger,c1,c2),wire)
private def encSplitReply : SplitWinnerRefinement.Reply → Json
  | .waiting => tag "waiting" | .granted => tag "granted" | .refunded => tag "refunded"
  | .dispatched => tag "dispatched" | .applied => tag "applied" | .deduplicated => tag "deduplicated"
  | .rejected => tag "rejected" | .fenced => tag "fenced" | .recorded => tag "recorded"
  | .joined d => obj [("tag", tag "joined"), ("report", encReport d)]
private def encSplitObs : SplitWinnerRefinement.Obs → Json
  | none => tag "crash"
  | some (.inl r) => addressed "child1" (encSplitReply r)
  | some (.inr r) => addressed "child2" (encSplitReply r)
private def encSplitAction : SplitWinnerRefinement.Command → Json
  | .grant => tag "grant" | .refund => tag "refund"
  | .dispatch k => obj [("tag", tag "dispatch"), ("key", num k)]
  | .commit => tag "commit" | .installFence => tag "installFence"
  | .recordWinner => tag "recordWinner" | .joinAck => tag "joinAck"
private def decSplitAction (bound : Nat) (j : Json) : Except String SplitWinnerRefinement.Command := do
  if let .ok t := str j then
    match t with
    | "grant" => pure .grant | "refund" => pure .refund | "commit" => pure .commit
    | "installFence" => pure .installFence | "recordWinner" => pure .recordWinner
    | "joinAck" => pure .joinAck | _ => throw "unknown split command"
  else
    if (← field j "tag" >>= str) == "dispatch" then pure (.dispatch (← boundedKey bound j))
    else throw "unknown split command"
private def encSplitCmd : SplitWinnerRefinement.Cmd → Json
  | .inl a => command "child1" (encSplitAction a)
  | .inr a => command "child2" (encSplitAction a)
private def decSplitCmd (bound : Nat) (j : Json) : Except String SplitWinnerRefinement.Cmd := do
  let role ← field j "role" >>= str
  let a ← field j "command" >>= decSplitAction bound
  match role with
  | "child1" => pure (.inl a) | "child2" => pure (.inr a)
  | _ => throw "unknown child"

/-- Finite dispatch keys are 0 through keys-1; state coordinates remain unbounded.
Split public observations are the addressed exact audit view, not a public scheduler projection. -/
def remoteModel (name : String) (config : Json) : Except String Model := do
  let keys ← getNat config "keys"
  if keys == 0 then throw "keys must be positive"
  let query ← getNat config "query"
  if name == "remote-delegation" then
    let fenced ← getBool config "fenced"
    let idempotent ← getBool config "idempotent"
    let ack ← getBool config "publicAck"
    let cmds : List RemoteDelegation.Cmd := (List.range keys).map (fun k => .inl (.dispatch k)) ++
      [.inl .revoke, .inl .localReceipt, .inr ()]
    pure (fromEnum (RemoteDelegation.enumeration fenced idempotent query) RemoteDelegation.start cmds encRemoteState decRemoteState
      encRemoteCmd (decRemoteCmd keys) encRemoteObs
      (fun o => encPublic (RemoteDelegation.pubRecipient ack (SourceOracle.RemotePublicEvidence.route o))) decReport)
  else if name == "durable-in-flight" then
    let ack ← getBool config "publicAck"
    let cmds : List DurableInFlight.Cmd := (List.range keys).map Sum.inl ++ [.inr ()]
    pure (fromEnum (DurableInFlight.enumeration query) DurableInFlight.start cmds encDurableState decDurableState
      encDurableCmd (decDurableCmd keys) encDurableObs
      (fun o => encPublic (DurableInFlight.pub ack (DurableInFlight.route o))) decReport)
  else if name == "split-winner" then
    let actions : List SplitWinnerRefinement.Command := [.grant, .refund, .commit, .installFence, .recordWinner, .joinAck] ++
      (List.range keys).map SplitWinnerRefinement.Command.dispatch
    let cmds : List SplitWinnerRefinement.Cmd := actions.map Sum.inl ++ actions.map Sum.inr
    pure (fromEnum (SplitWinnerRefinement.enumeration query) SplitWinnerRefinement.start cmds encSplitState decSplitState
      encSplitCmd (decSplitCmd keys) encSplitObs encSplitObs decReport)
  else throw "unsupported remote model"
end Core3Oracle
