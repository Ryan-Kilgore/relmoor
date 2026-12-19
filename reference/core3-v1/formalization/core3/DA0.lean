import Terminal

namespace Core3.DA0
open SourceOracle

structure DA0State where
  score : Int
  slot : Option Bool
  budget : Nat
  deriving DecidableEq, Repr

inductive DA0Cmd where
  | arrival (p : Bool)
  | service
  | finish (p : Bool)
  | query
  deriving DecidableEq, Repr

inductive DA0Obs where
  | admitted | refused | noPending
  | completed (p bit : Bool)
  | answer (b : Bool)
  | blocked
  deriving DecidableEq, Repr

def scoreDelta (p y : Bool) : Int := (if p then 1 else -1) + (if y then 2 else -2)

def recommends (x : Int) : Bool := decide (0 < x)

/-- Raw input/output semantics. Blocked and refused requests are observable
stutters, not missing rows. The sensing choice is environmental and public in
its completion report; no probability is assigned to either bit. -/
inductive da0Step : DA0State → DA0Cmd → DA0Obs → DA0State → Prop where
  | admitted (x k p) : da0Step ⟨x,none,k+1⟩ (.arrival p) .admitted ⟨x,some p,k+1⟩
  | refuse (x k q p) : da0Step ⟨x,some q,k+1⟩ (.arrival p) .refused ⟨x,some q,k+1⟩
  | blockArrival (x slot p) : da0Step ⟨x,slot,0⟩ (.arrival p) .blocked ⟨x,slot,0⟩
  | emptyService (x k) : da0Step ⟨x,none,k⟩ .service .noPending ⟨x,none,k⟩
  | blockService (x p) : da0Step ⟨x,some p,0⟩ .service .blocked ⟨x,some p,0⟩
  | service (x k p y) : da0Step ⟨x,some p,k+1⟩ .service (.completed p y)
      ⟨x + scoreDelta p y,none,k⟩
  | finishEmpty (x k p y) : da0Step ⟨x,none,k+1⟩ (.finish p) (.completed p y)
      ⟨x + scoreDelta p y,none,k⟩
  | finishOccupied (x k q p y) : da0Step ⟨x,some q,k+2⟩ (.finish p) (.completed p y)
      ⟨x + scoreDelta p y,some q,k+1⟩
  | blockFinish (x slot p) : da0Step ⟨x,slot,0⟩ (.finish p) .blocked ⟨x,slot,0⟩
  | last_budget_conflict (x q p) : da0Step ⟨x,some q,1⟩ (.finish p) .blocked ⟨x,some q,1⟩
  | query (s) : da0Step s .query (.answer (recommends s.score)) s

/-- The control contract blocks futile requests and requires handoff at clean
exhaustion. Raw queries there still have an I/O meaning for external contexts. -/
def da0Permitted (s : DA0State) : DA0Cmd → Prop
  | .arrival _ => 0 < s.budget ∧ s.slot = none
  | .service => 0 < s.budget ∧ s.slot ≠ none
  | .finish _ => 0 < s.budget ∧ (s.slot = none ∨ 1 < s.budget)
  | .query => 0 < s.budget

def da0Terminal (s : DA0State) (d : Bool) : Prop :=
  s.budget = 0 ∧ s.slot = none ∧ d = recommends s.score

def da0Source : TermSource DA0State DA0Cmd DA0Obs Bool := ⟨⟨da0Step,da0Permitted⟩,da0Terminal⟩

def pendingSafe (s : DA0State) : Prop := s.slot = none ∨ 0 < s.budget

theorem pendingSafe_step {s a o t} (h : pendingSafe s) (step : da0Step s a o t) : pendingSafe t := by
  cases step <;> first | exact h | simp [pendingSafe]

theorem step_cost {s a o t} (step : da0Step s a o t) : t.budget ≤ s.budget := by
  cases step <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

def da0Cmds : List DA0Cmd := [.service,.finish true,.finish false,.arrival true,.arrival false,.query]

@[simp] theorem mem_da0Cmds (a : DA0Cmd) : a ∈ da0Cmds := by
  cases a with
  | service => decide
  | query => decide
  | arrival p => cases p <;> decide
  | finish p => cases p <;> decide

private def completions (x : Int) (slot : Option Bool) (k : Nat) (p : Bool) : List (DA0Obs × DA0State) :=
  [(.completed p false,⟨x + scoreDelta p false,slot,k⟩),
    (.completed p true,⟨x + scoreDelta p true,slot,k⟩)]

private def da0Rows : DA0State → DA0Cmd → List (DA0Obs × DA0State)
  | ⟨x,none,k+1⟩, .arrival p => [(.admitted,⟨x,some p,k+1⟩)]
  | s@⟨_,some _,_+1⟩, .arrival _ => [(.refused,s)]
  | s@⟨_,_,0⟩, .arrival _ => [(.blocked,s)]
  | s@⟨_,none,_⟩, .service => [(.noPending,s)]
  | s@⟨_,some _,0⟩, .service => [(.blocked,s)]
  | ⟨x,some p,k+1⟩, .service => completions x none k p
  | s@⟨_,_,0⟩, .finish _ => [(.blocked,s)]
  | ⟨x,none,k+1⟩, .finish p => completions x none k p
  | s@⟨_,some _,1⟩, .finish _ => [(.blocked,s)]
  | ⟨x,some q,k+2⟩, .finish p => completions x (some q) (k+1) p
  | s, .query => [(.answer (recommends s.score),s)]

private theorem da0Rows_iff (s : DA0State) (a : DA0Cmd) (o : DA0Obs) (t : DA0State) :
    (o,t) ∈ da0Rows s a ↔ da0Step s a o t := by
  constructor
  · intro h
    obtain ⟨x,slot,k⟩ := s
    cases a <;> cases slot <;> cases k <;>
      first
      | (simp only [da0Rows, completions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
         first | (obtain ⟨rfl,rfl⟩ := h <;> constructor) |
           (rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor))
      | (rename_i k; cases k <;>
           simp only [da0Rows, completions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
           first | (obtain ⟨rfl,rfl⟩ := h <;> constructor) |
             (rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor))
  · intro h
    cases h <;> first
      | (solve | simp [da0Rows])
      | (rename_i y; cases y <;> simp [da0Rows, completions])

def da0Enum : TermEnum DA0State DA0Cmd DA0Obs Bool where
  successors := da0Rows
  permitted s a := match a with
    | .arrival _ => decide (0 < s.budget) && s.slot.isNone
    | .service => decide (0 < s.budget) && s.slot.isSome
    | .finish _ => decide (0 < s.budget) && (s.slot.isNone || decide (1 < s.budget))
    | .query => decide (0 < s.budget)
  terminal s d := decide (s.budget = 0) && s.slot.isNone && (d == recommends s.score)

theorem da0Corresponds : TermCorresponds da0Source da0Enum := by
  refine ⟨⟨da0Rows_iff,?_⟩,?_⟩
  · intro s a
    cases a <;> simp [da0Enum, da0Source, da0Permitted, Bool.and_eq_true, Bool.or_eq_true,
      Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
  · intro s d
    simp [da0Enum, da0Source, da0Terminal, Bool.and_eq_true, Option.isNone_iff_eq_none, and_assoc]

def edgeA : DA0State := ⟨-2,some true,1⟩
def edgeB : DA0State := ⟨0,some true,1⟩

/-- Dropping just one environmental outcome is an adapter bug, even when
synthesis or certification over the resulting rows succeeds. -/
def da0EnumOmitted : TermEnum DA0State DA0Cmd DA0Obs Bool :=
  { da0Enum with successors := fun s a => match a with
    | .service => (da0Enum.successors s a).filter fun (o,_) => match o with
        | .completed _ false => false
        | _ => true
    | _ => da0Enum.successors s a }

theorem da0EnumOmitted_not_corresponds : ¬ TermCorresponds da0Source da0EnumOmitted := by
  intro h
  have edge : da0Source.step edgeA .service (.completed true false) ⟨-3,none,0⟩ :=
    da0Step.service (-2) 0 true false
  exact (by decide : (DA0Obs.completed true false, (⟨-3,none,0⟩ : DA0State)) ∉
    da0EnumOmitted.successors edgeA .service) ((h.1.1 ..).mpr edge)

private def brokenController : Moore (Action DA0Cmd Bool) DA0Obs Bool :=
  ⟨fun done => if done then .stop true else .cont .service, fun _ _ => true⟩

theorem omitted_branch_false_acceptance :
    let cert := [(edgeA,false),(⟨1,none,0⟩,true)]
    certifyTerminalInitial da0EnumOmitted brokenController cert [edgeA] false = true ∧
    certifyTerminalInitial da0Enum brokenController cert [edgeA] false = false := by decide

/-- Even at a fixed port and score, the finish guard is not a conjunction of
independent decision-carrier/budget and mailbox permissions. -/
theorem permission_does_not_factor : ¬ ∃ (decision : Int → Nat → Prop) (mail : Option Bool → Prop),
    ∀ s, pendingSafe s → (da0Permitted s (.finish true) ↔ decision s.score s.budget ∧ mail s.slot) := by
  rintro ⟨decision,mail,factor⟩
  have d := (factor ⟨0,none,1⟩ (Or.inl rfl)).mp (by simp [da0Permitted])
  have m := (factor ⟨0,some true,2⟩ (Or.inr (by decide))).mp
    (by simp [da0Permitted])
  exact (by simp [da0Permitted] : ¬ da0Permitted ⟨0,some true,1⟩ (.finish true))
    ((factor ⟨0,some true,1⟩ (Or.inr (by decide))).mpr ⟨d.1,m.2⟩)

end Core3.DA0
