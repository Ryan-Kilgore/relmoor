import Moore

/-!
A bounded executable compulsory-safety oracle for a supplied Moore controller.
The executable tables are separate from the relational source semantics.  The
correspondence theorem requires exact enumeration of *joint* observation/state
successors and agreement of the permission test with the source predicate.
No finite universe of states, commands, or observations is assumed.
-/

namespace SourceOracle
open Core3 (Moore)

universe u v w x

structure Source (S : Type u) (A : Type v) (O : Type w) where
  step : S → A → O → S → Prop
  permitted : S → A → Prop

structure Enumeration (S : Type u) (A : Type v) (O : Type w) where
  successors : S → A → List (O × S)
  permitted : S → A → Bool

/-- Every pair in the list is an actual source transition, and every actual
transition occurs in the list. Duplicates are harmless. -/
def Corresponds {S : Type u} {A : Type v} {O : Type w}
    (src : Source S A O) (e : Enumeration S A O) : Prop :=
  (∀ s a o t, (o, t) ∈ e.successors s a ↔ src.step s a o t) ∧
  (∀ s a, e.permitted s a = true ↔ src.permitted s a)

/-- Compulsory readiness requires both permission and an actual successor. -/
def Ready {S : Type u} {A : Type v} {O : Type w}
    (src : Source S A O) (s : S) (a : A) : Prop :=
  src.permitted s a ∧ ∃ o t, src.step s a o t

/-- A path of at most `n` transitions, retaining actual source edges and the
controller memory at its endpoint. `here` permits stopping at every prefix. -/
inductive Path {S : Type u} {A : Type v} {O : Type w} {M : Type x}
    (src : Source S A O) (ctl : Moore A O M) : Nat → S → M → S → M → Prop where
  | here (n : Nat) (s : S) (m : M) : Path src ctl n s m s m
  | next {n : Nat} {s t z : S} {m q : M} {o : O} :
      src.step s (ctl.move m) o t →
      Path src ctl n t (ctl.update m o) z q →
      Path src ctl (n + 1) s m z q

/-- Checks readiness at every prefix of length at most `n`, including both the
initial configuration and depth `n`. The initial state and memory are explicit. -/
def Safe {S : Type u} {A : Type v} {O : Type w} {M : Type x}
    (src : Source S A O) (ctl : Moore A O M) (n : Nat) (s : S) (m : M) : Prop :=
  ∀ t q, Path src ctl n s m t q → Ready src t (ctl.move q)

def readyTest (permitted : Bool) (row : List α) : Bool :=
  permitted && row.any (fun _ => true)

/-- Search is finite because depth and every enumerated successor list are
finite. At depth zero readiness is still checked, including non-deadlock. -/
def check {S : Type u} {A : Type v} {O : Type w} {M : Type x}
    (e : Enumeration S A O) (ctl : Moore A O M) : Nat → S → M → Bool
  | 0, s, m =>
      let a := ctl.move m
      readyTest (e.permitted s a) (e.successors s a)
  | n + 1, s, m =>
      let a := ctl.move m
      let row := e.successors s a
      readyTest (e.permitted s a) row &&
        row.all (fun p => check e ctl n p.2 (ctl.update m p.1))

/-- All listed possible initial states are checked, with one supplied initial
controller memory. The empty list is vacuously safe. Coverage of the actual
initial uncertainty is a separate source-side obligation. -/
def checkInitial {S : Type u} {A : Type v} {O : Type w} {M : Type x}
    (e : Enumeration S A O) (ctl : Moore A O M)
    (n : Nat) (initial : List S) (m : M) : Bool :=
  initial.all (fun s => check e ctl n s m)

theorem readyTest_iff {S : Type u} {A : Type v} {O : Type w}
    {src : Source S A O} {e : Enumeration S A O} (h : Corresponds src e)
    (s : S) (a : A) : readyTest (e.permitted s a) (e.successors s a) = true ↔ Ready src s a := by
  simp only [readyTest, Bool.and_eq_true, List.any_eq_true,
    and_true, h.2 s a, Ready]
  constructor
  · rintro ⟨hp, ⟨⟨o, t⟩, hm⟩⟩
    exact ⟨hp, o, t, (h.1 s a o t).1 hm⟩
  · rintro ⟨hp, o, t, hs⟩
    exact ⟨hp, ⟨(o, t), (h.1 s a o t).2 hs⟩⟩

/-- Soundness and completeness are relative to the independent source
relations, not merely to the enumeration checking itself. -/
theorem check_iff_safe {S : Type u} {A : Type v} {O : Type w} {M : Type x}
    {src : Source S A O} {e : Enumeration S A O} (h : Corresponds src e)
    (ctl : Moore A O M) (n : Nat) (s : S) (m : M) :
    check e ctl n s m = true ↔ Safe src ctl n s m := by
  induction n generalizing s m with
  | zero =>
      simp only [check, readyTest_iff h]
      constructor
      · intro hr t q path
        cases path with
        | here => exact hr
      · intro hs
        exact hs s m (Path.here 0 s m)
  | succ n ih =>
      have parts : check e ctl (n + 1) s m = true ↔
          Ready src s (ctl.move m) ∧
          ∀ o t, src.step s (ctl.move m) o t →
            Safe src ctl n t (ctl.update m o) := by
        simp only [check, Bool.and_eq_true, List.all_eq_true, readyTest_iff h]
        constructor
        · rintro ⟨hr, hall⟩
          refine ⟨hr, ?_⟩
          intro o t edge
          exact (ih t (ctl.update m o)).1 (hall (o, t) ((h.1 s (ctl.move m) o t).2 edge))
        · rintro ⟨hr, hall⟩
          refine ⟨hr, ?_⟩
          rintro ⟨o, t⟩ mem
          exact (ih t (ctl.update m o)).2 (hall o t ((h.1 s (ctl.move m) o t).1 mem))
      rw [parts]
      constructor
      · rintro ⟨hr, tails⟩ t q path
        cases path with
        | here => exact hr
        | next edge rest => exact tails _ _ edge _ _ rest
      · intro hs
        refine ⟨hs s m (Path.here (n + 1) s m), ?_⟩
        intro o t edge z q path
        exact hs z q (Path.next edge path)

/-- The list is only an executable representation of initial uncertainty;
this theorem requires it to cover the independently specified initial set. -/
theorem checkInitial_iff {S : Type u} {A : Type v} {O : Type w} {M : Type x}
    {src : Source S A O} {e : Enumeration S A O} (h : Corresponds src e)
    (ctl : Moore A O M) (n : Nat) (initial : List S) (m : M) :
    checkInitial e ctl n initial m = true ↔
      ∀ s, s ∈ initial → Safe src ctl n s m := by
  simp only [checkInitial, List.all_eq_true, check_iff_safe h]

theorem initial_coverage_sound {S : Type u} {A : Type v} {O : Type w} {M : Type x}
    {src : Source S A O} {e : Enumeration S A O} (h : Corresponds src e)
    (ctl : Moore A O M) (n : Nat) (initial : List S) (m : M)
    (possible : S → Prop) (covers : ∀ s, possible s → s ∈ initial)
    (passed : checkInitial e ctl n initial m = true) :
    ∀ s, possible s → Safe src ctl n s m := by
  intro s hs
  exact (checkInitial_iff h ctl n initial m).1 passed s (covers s hs)

namespace Examples

/-- Independent source relation: from zero the two observations lead to
different successors; every other state has a true-observation self-loop. -/
def relational : Source Nat Unit Bool where
  step s _ o t :=
    (s = 0 ∧ ((o = true ∧ t = 1) ∨ (o = false ∧ t = 2))) ∨
      (s ≠ 0 ∧ o = true ∧ t = s)
  permitted s _ := s ≠ 2

instance (s : Nat) (a : Unit) (o : Bool) (t : Nat) :
    Decidable (relational.step s a o t) := by
  change Decidable ((s = 0 ∧ ((o = true ∧ t = 1) ∨ (o = false ∧ t = 2))) ∨
    (s ≠ 0 ∧ o = true ∧ t = s))
  infer_instance

def branching : Enumeration Nat Unit Bool where
  successors s _ := if s == 0 then [(true, 1), (false, 2)] else [(true, s)]
  permitted s _ := s != 2

theorem branching_corresponds : Corresponds relational branching := by
  constructor
  · intro s a o t
    by_cases hs : s = 0
    · subst s
      simp [branching, relational]
    · simp [branching, relational, hs]
  · intro s a
    simp [branching, relational]


def controller : Moore Unit Bool Unit where
  move _ := ()
  update _ _ := ()


-- These evaluate the independent relational source itself, not the table.
#eval decide (relational.step 0 () false 2) -- true
#eval decide (relational.step 0 () false 1) -- false
-- The bad state is not visited at depth zero; the second branch exposes it.
#eval check branching controller 0 0 () -- true
#eval check branching controller 1 0 () -- false
#eval checkInitial branching controller 3 [1] () -- true
#eval checkInitial branching controller 1 [0, 1] () -- false

end Examples
end SourceOracle
