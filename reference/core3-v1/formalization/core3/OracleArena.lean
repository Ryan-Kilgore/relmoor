import Certificate
import Simulation

namespace Core3

/-- Forget validity, retaining exactly the arena's permission and paired steps.
A game map supplies validity of the related states separately. -/
def Arena.asSource (G : Arena) : SourceOracle.Source G.State G.Cmd G.Obs :=
  ⟨G.step, fun s a => a ∈ G.allow s⟩

end Core3

namespace SourceOracle
open Core3

variable {S A O : Type*}

/-- The rows themselves as a relational arena, with all states valid. -/
abbrev Enumeration.arena (e : Enumeration S A O) : Arena where
  State := S
  Cmd := A
  Obs := O
  step s a o t := (o,t) ∈ e.successors s a
  valid _ := True
  closed _ _ := trivial
  allow s a := e.permitted s a = true

theorem Enumeration.arena_corresponds (e : Enumeration S A O) :
    Corresponds e.arena.asSource e := ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Keep the complete rows, but require the represented universe to be
closed under every command. Ambient states need not be finite. -/
abbrev Enumeration.closedArena (e : Enumeration S A O) (states : List S)
    (closed : ∀ s ∈ states, ∀ a, ∀ p ∈ e.successors s a, p.2 ∈ states) : Arena where
  State := S
  Cmd := A
  Obs := O
  step s a o t := (o,t) ∈ e.successors s a
  valid s := s ∈ states
  closed hs edge := closed _ hs _ (_,_) edge
  allow s a := e.permitted s a = true

theorem Enumeration.closedArena_corresponds (e : Enumeration S A O) (states : List S)
    (closed : ∀ s ∈ states, ∀ a, ∀ p ∈ e.successors s a, p.2 ∈ states) :
    Corresponds (e.closedArena states closed).asSource e :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end SourceOracle
