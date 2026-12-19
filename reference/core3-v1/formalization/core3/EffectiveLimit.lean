/-
A choice-free deterministic safety presentation and its effective reduction
boundary.  The machine operations and the description translation below are
inputs, not operations recovered from an arbitrary Lean function.

External provenance: Dudenhefner, "Certified Decision Procedures for
Two-Counter Machines", FSCD 2022, Definition 2 and Theorem 6, states
undecidability for the specified CM2 instruction set.  That source result,
a CM2 interpreter, and any encoding of CM2 descriptions are not proved or
assumed here.  The reduction below applies when the stated executable
translation and semantic adequacy premises are supplied.
-/

namespace EffectiveLimit

/-- Executable operations of a deterministic machine; no source code is
    extracted from these functions. -/
structure Machine where
  Config : Type
  initial : Config
  tick : Config → Config
  halt : Config → Bool

/-- Iterate without requiring halting configurations to stutter. -/
def iterate {α : Type} (step : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iterate step n (step s)

def ReachesHalt (m : Machine) : Prop :=
  ∃ n, m.halt (iterate m.tick n m.initial) = true

def NeverHalts (m : Machine) : Prop :=
  ∀ n, m.halt (iterate m.tick n m.initial) = false

/-- A deterministic presentation with precisely one command and report. -/
structure Presentation where
  State : Type
  initial : State
  transition : State → Unit → State × Unit
  safe : State → Bool

/-- Execute a finite command history, including the empty history. -/
def run (p : Presentation) : p.State → List Unit → p.State
  | s, [] => s
  | s, c :: cs => run p (p.transition s c).1 cs

def AllPrefixSafe (p : Presentation) : Prop :=
  ∀ commands : List Unit, p.safe (run p p.initial commands) = true

/-- Every command advances the supplied machine once and reports unit. -/
def present (m : Machine) : Presentation where
  State := m.Config
  initial := m.initial
  transition := fun s _ => (m.tick s, ())
  safe := fun s => !m.halt s

 theorem run_present (m : Machine) (s : m.Config) (commands : List Unit) :
    run (present m) s commands = iterate m.tick commands.length s := by
  induction commands generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simpa [run, present, iterate] using ih (m.tick s)

/-- Compulsory safety for all finite command histories is exactly absence
    of a halting configuration at every iterate, including the initial one. -/
theorem present_safe_iff_neverHalts (m : Machine) :
    AllPrefixSafe (present m) ↔ NeverHalts m := by
  constructor
  · intro h n
    have h' := h (List.replicate n ())
    change !m.halt (run (present m) m.initial (List.replicate n ())) = true at h'
    rw [run_present] at h'
    simpa using h'
  · intro h commands
    change !m.halt (run (present m) m.initial commands) = true
    rw [run_present]
    simpa using h commands.length

/-- A target description language and its interpretation.  Its descriptions
    need not be machine functions, and the interpretation need not be injective. -/
structure PresentationLanguage where
  Code : Type
  meaning : Code → Presentation

/-- The only computational reduction assumption is a supplied function on
    descriptions.  Adequacy is a separate proposition about its meaning. -/
structure Translation (Source : Type) (meaning : Source → Machine)
    (target : PresentationLanguage) where
  encode : Source → target.Code
  adequate : ∀ code, AllPrefixSafe (target.meaning (encode code)) ↔
    NeverHalts (meaning code)

/-- The canonical presentation establishes adequacy whenever a concrete
    description encoder represents it exactly. -/
theorem translation_adequate_of_present
    {Source : Type} (meaning : Source → Machine)
    (target : PresentationLanguage) (encode : Source → target.Code)
    (represents : ∀ code, target.meaning (encode code) = present (meaning code)) :
    ∀ code, AllPrefixSafe (target.meaning (encode code)) ↔
      NeverHalts (meaning code) := by
  intro code
  rw [represents code]
  exact present_safe_iff_neverHalts (meaning code)

/-- Correctness of a supplied Boolean function concerns interpreted
    unbounded runs, not merely consistency of a finite table.  A Lean
    function type alone does not certify an effective description. -/
def CheckerCorrect (target : PresentationLanguage)
    (check : target.Code → Bool) : Prop :=
  ∀ code, check code = true ↔ AllPrefixSafe (target.meaning code)

/-- If `encode` and `check` have executable implementations, their
    composition is executable.  Its correctness additionally requires the
    independent translation and checker correctness premises. -/
def nonhaltingCheck {Source : Type} {meaning : Source → Machine}
    {target : PresentationLanguage} (translation : Translation Source meaning target)
    (check : target.Code → Bool) (code : Source) : Bool :=
  check (translation.encode code)

theorem nonhaltingCheck_correct {Source : Type} {meaning : Source → Machine}
    {target : PresentationLanguage} (translation : Translation Source meaning target)
    (check : target.Code → Bool) (correct : CheckerCorrect target check) :
    ∀ code, nonhaltingCheck translation check code = true ↔
      NeverHalts (meaning code) := by
  intro code
  exact (correct (translation.encode code)).trans (translation.adequate code)

/-- The complemented checker gives a halting decision in the usual
    two-sided sense: it answers true on every halting machine and false on
    every nonhalting machine.  No finite halting witness is extracted from
    the checker's answer. -/
def haltingCheck {Source : Type} {meaning : Source → Machine}
    {target : PresentationLanguage} (translation : Translation Source meaning target)
    (check : target.Code → Bool) (code : Source) : Bool :=
  !(nonhaltingCheck translation check code)

theorem haltingCheck_correct {Source : Type} {meaning : Source → Machine}
    {target : PresentationLanguage} (translation : Translation Source meaning target)
    (check : target.Code → Bool) (correct : CheckerCorrect target check) :
    ∀ code, (ReachesHalt (meaning code) → haltingCheck translation check code = true) ∧
      (NeverHalts (meaning code) → haltingCheck translation check code = false) := by
  intro code
  have hc := nonhaltingCheck_correct translation check correct code
  constructor
  · rintro ⟨n, hn⟩
    cases h : nonhaltingCheck translation check code with
    | false => simp [haltingCheck, h]
    | true =>
      have hnever := hc.mp h
      have hf := hnever n
      rw [hn] at hf
      cases hf
  · intro hnever
    have h := hc.mpr hnever
    simp [haltingCheck, h]


end EffectiveLimit
