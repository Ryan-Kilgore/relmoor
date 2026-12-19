import Lean.Data.Json
import Terminal

namespace Core3Oracle
open Lean

abbrev obj := Json.mkObj

def arr (xs : List Json) : Json := .arr xs.toArray

abbrev field := Json.getObjVal?

def fin (n : Nat) (j : Json) : Except String (Fin n) := do
  let i ← j.getNat?
  if h : i < n then return ⟨i, h⟩
  throw s!"expected an index below {n}, got {i}"

def listOf (decode : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM decode

def optionOf (decode : Json → Except String α) (j : Json) : Except String (Option α) :=
  match j with
  | .null => .ok none
  | _ => some <$> decode j

def encodeOption (encode : α → Json) : Option α → Json
  | none => .null
  | some x => encode x

structure Outcome where
  observation : Json
  successor : Json
  publicObservation : Json

structure Model where
  initial : Json
  commands : List Json
  row : Json → Json → Except String (Bool × List Outcome)
  terminal : Json → Json → Except String Bool
  facts : Json := .null

def fromEnum (table : SourceOracle.TermEnum S A O D) (initial : S) (commands : List A)
    (encodeState : S → Json) (decodeState : Json → Except String S)
    (encodeCommand : A → Json) (decodeCommand : Json → Except String A)
    (encodeObs publicObs : O → Json) (decodeReport : Json → Except String D) : Model where
  initial := encodeState initial
  commands := commands.map encodeCommand
  row s a := do
    let s ← decodeState s
    let a ← decodeCommand a
    return (table.permitted s a, (table.successors s a).map fun (o, t) =>
      ⟨encodeObs o, encodeState t, publicObs o⟩)
  terminal s d := table.terminal <$> decodeState s <*> decodeReport d

end Core3Oracle
