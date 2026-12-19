import Simulation

namespace Core3
universe u v w x y z

/-- A stateful execution projection, not a public strategy translation. It may
consume one source round without taking any target round. -/
structure StutterMap {S : Type u} {A : Type v} {O : Type w}
    {T : Type x} {B : Type y} {P : Type z} (m : Step S A O) (n : Step T B P) where
  project : S → T
  route : S → A → Option B
  report : S → A → O → P
  square : ∀ {s a o s'}, m s a o s' → match route s a with
    | none => project s = project s'
    | some b => n (project s) b (report s a o) (project s')

namespace StutterMap
variable {m : Step S A O} {n : Step T B P}

/-- The projected word is determined by the *concrete* source path, not
necessarily by the public word alone. -/
inductive Routes (f : StutterMap m n) : S → List (A × O) → S → List (B × P) → Prop
  | nil (s) : Routes f s [] s []
  | cons {s a o s' w t v} : m s a o s' → Routes f s' w t v →
      Routes f s ((a,o)::w) t (((f.route s a).map (fun b => (b,f.report s a o))).toList ++ v)

theorem projects (f : StutterMap m n) {s w t} (h : StepTrace m s w t) :
    ∃ v, f.Routes s w t v ∧ StepTrace n (f.project s) v (f.project t) := by
  induction h with
  | nil => exact ⟨[],.nil _,.nil _⟩
  | @cons s s' t a o w edge _ ih =>
    obtain ⟨v,route,path⟩ := ih
    refine ⟨_,.cons edge route,?_⟩
    have square := f.square edge
    cases e : f.route s a with
    | none => simp only [e] at square ⊢; exact square ▸ path
    | some b => simp only [e] at square ⊢; exact .cons square path

end StutterMap
namespace Dispatch

/-- Inl updates authority; inr requests an effect. The guard is checked in the
same source round as the effect, not at an earlier grant observation. -/
def effect : Step Nat Unit Nat := fun s _ o t => o = s+1 ∧ t = s+1

def step : Step (Bool × Nat) (Bool ⊕ Unit) (Option Nat) := fun s cmd o t =>
  match cmd with
  | .inl grant => o = none ∧ t = (grant,s.2)
  | .inr _ => if s.1 then o = some (s.2+1) ∧ t = (true,s.2+1)
              else o = none ∧ t = s

def erase : StutterMap step effect where
  project := Prod.snd
  route s cmd := match cmd with
    | .inl _ => none
    | .inr _ => if s.1 then some () else none
  report _ _ o := o.getD 0
  square := by
    rintro ⟨g,k⟩ (b|⟨⟩) o t h
    · rcases h with ⟨rfl,rfl⟩; rfl
    · cases g <;> simp [step] at h <;> obtain ⟨rfl,rfl⟩ := h
      · rfl
      · exact ⟨rfl,rfl⟩

theorem no_stateless_route : ¬ ∃ f : (Bool ⊕ Unit) → Option Unit,
    ∀ s a, erase.route s a = f a := by
  rintro ⟨f,h⟩
  have bad := (h (false,0) (.inr ())).trans (h (true,0) (.inr ())).symm
  cases bad

theorem revoke_blocks : erase.Routes (true,0) [(.inl false,none),(.inr (),none)] (false,0) [] :=
  .cons (s' := (false,0)) ⟨rfl,rfl⟩ (.cons ⟨rfl,rfl⟩ (.nil _))

end Dispatch
end Core3
