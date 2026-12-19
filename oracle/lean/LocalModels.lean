import Common
import FenceTags
import Retention
import MailboxDurable

namespace Core3Oracle
open Lean

private def nat (j : Json) : Except String Nat := j.getNat?
private def bool (j : Json) : Except String Bool := j.getBool?
private def str (j : Json) : Except String String := j.getStr?
private def jnat (n : Nat) : Json := toJson n
private def jbool (b : Bool) : Json := toJson b
private def tag (s : String) : Json := Json.str s
private def getNat (j : Json) (k : String) : Except String Nat := do nat (← field j k)
private def getTag (j : Json) : Except String String := do str (← field j "tag")
private def taggedId (t : String) (i : Nat) : Json := obj [("tag", tag t), ("id", jnat i)]

private def fenceSlot (p : Fin m × Bool) : Json :=
  obj [("tag", jnat p.1.val), ("spent", jbool p.2)]
private def decodeFenceSlot (m : Nat) (j : Json) : Except String (Fin m × Bool) := do
  return (← fin m (← field j "tag"), ← bool (← field j "spent"))
private def fenceState (s : SourceOracle.Contracts.FenceTags.Model h m) : Json :=
  obj [("current", jnat s.cur.val),
    ("slots", arr ((List.finRange h).map fun i => encodeOption fenceSlot (s.slots i)))]
private def decodeFenceState (h m : Nat) (j : Json) : Except String (SourceOracle.Contracts.FenceTags.Model h m) := do
  let cur ← fin m (← field j "current")
  let slots ← listOf (optionOf (decodeFenceSlot m)) (← field j "slots")
  if slots.length != h then throw "slots length must equal holders"
  return ⟨cur, fun i => (slots[i.val]?).getD none⟩
private def fenceCmd : SourceOracle.Contracts.Fence.Command h → Json
  | .acquire i => taggedId "acquire" i.val
  | .act i => taggedId "act" i.val
private def decodeFenceCmd (h : Nat) (j : Json) : Except String (SourceOracle.Contracts.Fence.Command h) := do
  let t ← getTag j
  let i ← fin h (← field j "id")
  match t with
  | "acquire" => return .acquire i
  | "act" => return .act i
  | _ => throw "unknown fence command"
private def fenceObs : SourceOracle.Contracts.FenceTags.Obs → Json
  | .acquired => tag "acquired"
  | .accepted => tag "accepted"
  | .stale => tag "stale"
  | .spent => tag "spent"
private def fenceReport (h : Nat) (j : Json) : Except String (SourceOracle.Contracts.FenceTags.Diagnosis h) := do
  return (← fin h (← field j "id"), ← bool (← field j "live"))

private def retentionState (s : SourceOracle.Contracts.Retention.Store (Fin m) c) : Json :=
  obj [("recent", arr (s.val.map fun i => jnat i.val))]
private def decodeRetentionState (m c : Nat) (j : Json) : Except String (SourceOracle.Contracts.Retention.Store (Fin m) c) := do
  let xs ← listOf (fin m) (← field j "recent")
  if p : xs.length ≤ c then return ⟨xs, p⟩ else throw "recent exceeds capacity"
private def retentionCmd : SourceOracle.Contracts.Retention.Command m → Json
  | .submit i => taggedId "submit" i.val
  | .probe i => taggedId "probe" i.val
private def decodeRetentionCmd (m : Nat) (j : Json) : Except String (SourceOracle.Contracts.Retention.Command m) := do
  let t ← getTag j
  let i ← fin m (← field j "id")
  match t with
  | "submit" => return .submit i
  | "probe" => return .probe i
  | _ => throw "unknown retention command"
private def retentionObs : SourceOracle.Contracts.Retention.Processing.Obs → Json
  | .retained => tag "retained"
  | .unknown => tag "unknown"
  | .processed => tag "processed"
private def retentionReport (m : Nat) (j : Json) : Except String (SourceOracle.Contracts.Retention.Diagnosis m) := do
  let i ← fin m (← field j "id")
  let s ← str (← field j "status")
  match s with
  | "retained" => return (i, .retained)
  | "unknown" => return (i, .unknown)
  | _ => throw "unknown retention status"

private def mailItem : SourceOracle.MailItem → Json
  | .work i => taggedId "work" i
  | .cancel i => taggedId "cancel" i
private def decodeMailItem (j : Json) : Except String SourceOracle.MailItem := do
  let t ← getTag j
  let i ← getNat j "id"
  match t with
  | "work" => return .work i
  | "cancel" => return .cancel i
  | _ => throw "unknown mailbox item"
private def mailEvent : SourceOracle.Mailbox.Event → Json
  | .arrive item => obj [("tag", tag "arrive"), ("item", mailItem item)]
  | .defer => obj [("tag", tag "defer")]
  | .service => obj [("tag", tag "service")]
private def decodeMailEvent (j : Json) : Except String SourceOracle.Mailbox.Event := do
  match ← getTag j with
  | "arrive" => return .arrive (← decodeMailItem (← field j "item"))
  | "defer" => return .defer
  | "service" => return .service
  | _ => throw "unknown mailbox event"
private def mailStore (s : SourceOracle.Mailbox.Store) : Json :=
  obj [("processed", arr (s.1.1.map jnat)), ("withdrawn", arr (s.1.2.map jnat)),
       ("queue", arr (s.2.map mailItem))]
private def decodeMailStore (j : Json) : Except String SourceOracle.Mailbox.Store := do
  return ((← listOf nat (← field j "processed"), ← listOf nat (← field j "withdrawn")),
    ← listOf decodeMailItem (← field j "queue"))
private def mailState (s : SourceOracle.Mailbox.State) : Json := mailStore s.1
private def decodeMailState (j : Json) : Except String SourceOracle.Mailbox.State := do
  return (← decodeMailStore j, (), ())
private def durableState (s : SourceOracle.MailboxDurable.World) : Json :=
  obj [("store", mailStore s.1), ("cache", jbool s.2)]
private def decodeDurableState (j : Json) : Except String SourceOracle.MailboxDurable.World := do
  return (← decodeMailStore (← field j "store"), ← bool (← field j "cache"))
private def mailCmd : SourceOracle.Mailbox.Cmd → Json
  | .inl i => taggedId "withdraw" i
  | .inr _ => obj [("tag", tag "environment")]
private def decodeMailCmd (bound : Nat) (j : Json) : Except String SourceOracle.Mailbox.Cmd := do
  match ← getTag j with
  | "withdraw" =>
    let i ← fin bound (← field j "id")
    return .inl i.val
  | "environment" => return .inr ()
  | _ => throw "unknown mailbox command"
private def mailResult : SourceOracle.Mailbox.Result → Json
  | .refused => tag "refused"
  | .deferred => tag "deferred"
  | .accepted => tag "accepted"
  | .empty => tag "empty"
  | .processed i => taggedId "processed" i
  | .withdrawn i => taggedId "withdrawn" i
  | .tooLate i => taggedId "tooLate" i
private def mailObs : SourceOracle.Mailbox.Obs → Json
  | .inl b => obj [("tag", tag "withdraw"), ("result", jbool b)]
  | .inr (e, r) => obj [("tag", tag "environment"), ("event", mailEvent e), ("result", mailResult r)]
private def durableObs (o : SourceOracle.MailboxDurable.Obs) : Json :=
  match o with
  | none => obj [("tag", tag "crash")]
  | some x => obj [("tag", tag "normal"), ("observation", mailObs x)]

/-- Finite adapters over the frozen executable tables. -/
def localModel (name : String) (config : Json) : Except String Model := do
  match name with
  | "fence-tags" =>
    let h ← getNat config "holders"
    let horizon ← getNat config "horizon"
    let delay ← getNat config "delay"
    let modulus ← getNat config "modulus"
    if h == 0 || horizon == 0 || modulus == 0 || decide (horizon + delay > modulus) then
      throw "holders, horizon and modulus must be positive and horizon + delay <= modulus"
    let zero ← fin modulus (jnat 0)
    let initial : SourceOracle.Contracts.FenceTags.Model h modulus :=
      ⟨zero, fun _ => none⟩
    let commands := (List.finRange h).flatMap fun i =>
      [SourceOracle.Contracts.Fence.Command.acquire i, .act i]
    let model := fromEnum (SourceOracle.Contracts.FenceTags.table h horizon delay modulus)
      initial commands fenceState (decodeFenceState h modulus) fenceCmd (decodeFenceCmd h)
      fenceObs fenceObs (fenceReport h)
    return { model with facts := obj [("config", config), ("state", tag "{current, slots:[null|{tag,spent}]}"),
      ("command", tag "{tag:acquire|act,id}"), ("report", tag "{id,live}")] }
  | "retention" =>
    let m ← getNat config "identities"
    let c ← getNat config "capacity"
    let allow ← listOf (fin m) (← field config "allow")
    let policy : SourceOracle.Contracts.Retention.Processing.Policy (Fin m) c :=
      fun _ i => allow.any fun x => x == i
    let commands := (List.finRange m).flatMap fun i =>
      [SourceOracle.Contracts.Retention.Command.submit i, .probe i]
    let model := fromEnum (SourceOracle.Contracts.Retention.Processing.table policy)
      SourceOracle.Contracts.Retention.empty commands retentionState (decodeRetentionState m c)
      retentionCmd (decodeRetentionCmd m) retentionObs retentionObs (retentionReport m)
    return { model with facts := obj [("config", config), ("state", tag "{recent:[id]} (newest first)"),
      ("command", tag "{tag:submit|probe,id}"), ("report", tag "{id,status:retained|unknown}"),
      ("allow", tag "IDs permitted to process, independent of state")] }
  | "mailbox" | "mailbox-durable" =>
    let capacity ← getNat config "capacity"
    let reserve ← getNat config "reserve"
    let bound ← getNat config "commandIds"
    let offers ← listOf decodeMailEvent (← field config "offers")
    let commands : List SourceOracle.Mailbox.Cmd :=
      (List.range bound).map Sum.inl ++ [Sum.inr ()]
    let facts := obj [("config", config),
      ("store", tag "{processed:[id],withdrawn:[id],queue:[{tag:work|cancel,id}]}"),
      ("durableState", tag "{store,cache}"),
      ("command", tag "{tag:withdraw,id}|{tag:environment}"),
      ("report", tag "mailbox store"),
      ("offers", tag "[{tag:arrive,item}|{tag:defer}|{tag:service}]")]
    if name == "mailbox" then
      let initial : SourceOracle.Mailbox.State := ((([], []), []), (), ())
      let model := fromEnum (SourceOracle.Mailbox.termEnum capacity reserve offers)
        initial commands mailState decodeMailState mailCmd (decodeMailCmd bound)
        mailObs mailObs decodeMailState
      return { model with facts := facts }
    else
      let initial : SourceOracle.MailboxDurable.World := ((([], []), []), false)
      let model := fromEnum (SourceOracle.MailboxDurable.enumeration capacity reserve offers)
        initial commands durableState decodeDurableState mailCmd (decodeMailCmd bound)
        durableObs durableObs decodeMailState
      return { model with facts := facts }
  | _ => throw s!"unsupported local model: {name}"

end Core3Oracle
