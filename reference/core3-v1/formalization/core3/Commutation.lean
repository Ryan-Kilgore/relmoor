import Simulation
import Moore
import Mathlib.Data.Multiset.Basic

namespace Core3.Commutation

/-- Set the selected bit, emitting the action's own tag. -/
def write (s : Bool × Bool) (a : Bool) : Bool × (Bool × Bool) :=
  (a, if a then (s.1,true) else (true,s.2))

def arena : Arena := stepArena (graph write) (fun _ => True) (by intros; trivial)
  (fun s a => a = false ∨ s.1 = true)

/-- A policy observes replies in their actual serial order. -/
def follows (p : List Bool → Bool) : List (Bool × Bool) → Prop
  | [] => True
  | (a,o) :: w => a = p [] ∧ follows (fun os => p (o :: os)) w

/-- Both paths exist physically and have equal endpoints and tagged reply bags.
Only left-first is permitted and follows the indicated two-state controller. -/
theorem swap_separation :
    let l := (false,false); let r := (true,true)
    let p := (⟨id, fun _ _ => true⟩ : Moore Bool Bool Bool).unfold false
    StepTrace arena.step (false,false) [l,r] (true,true) ∧
    StepTrace arena.step (false,false) [r,l] (true,true) ∧
    ([l,r] : Multiset (Bool × Bool)) = [r,l] ∧
    false ∈ arena.allow (false,false) ∧ true ∈ arena.allow (true,false) ∧
    true ∉ arena.allow (false,false) ∧ follows p [l,r] ∧ ¬ follows p [r,l] := by
  intro l r p
  refine ⟨.cons (s' := (true,false)) rfl (.cons rfl (.nil _)),
    .cons (s' := (false,true)) rfl (.cons rfl (.nil _)), ?_, Or.inl rfl, Or.inr rfl,
    ?_, ⟨rfl,rfl,trivial⟩, fun h => Bool.noConfusion h.1⟩
  · exact Quot.sound (List.Perm.swap _ _ [])
  · rintro (h | h) <;> cases h

end Core3.Commutation
