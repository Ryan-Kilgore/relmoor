import SharedCompose
import Obligation

namespace SourceOracle
namespace SharedObligationExamples
open Core3 (Moore)

inductive Gate where | free | left | right
  deriving DecidableEq

abbrev State := Gate × Bool × Bool

-- Peer 1 atomically takes a free credit. Peer 2 can defer release indefinitely.
private def left : Source (Gate × Bool) Unit Unit where
  step s _ _ t := s.1 = .free ∧ t = (.left, true)
  permitted s _ := s.1 = .free

private def leftEnum : Enumeration (Gate × Bool) Unit Unit where
  successors s _ := if s.1 = .free then [((), (.left, true))] else []
  permitted s _ := decide (s.1 = .free)

private def right : Source (Gate × Bool) Unit Bool where
  step s _ o t := (o, t) = (false, s) ∨ (s.1 = .right ∧ (o, t) = (true, (.free, false)))
  permitted _ _ := True

private def rightEnum : Enumeration (Gate × Bool) Unit Bool where
  successors s _ := if s.1 = .right then [(false, s), (true, (.free, false))] else [(false, s)]
  permitted _ _ := true

private theorem left_rows : Corresponds left leftEnum := by
  refine ⟨?_, fun _ _ => decide_eq_true_iff⟩
  rintro s a ⟨⟩ t
  simp only [leftEnum, left]
  by_cases h : s.1 = .free
  · rw [ite_eq_left h]
    simp only [List.mem_singleton, Prod.mk.injEq, h, true_and]
  · rw [ite_eq_right h]
    simp only [List.not_mem_nil, h, false_and]

private theorem right_rows : Corresponds right rightEnum := by
  refine ⟨?_, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩
  intro s a o t
  simp only [rightEnum, right]
  by_cases h : s.1 = .right
  · rw [ite_eq_left h]
    simp only [List.mem_cons, List.not_mem_nil, or_false, h, true_and]
  · rw [ite_eq_right h]
    simp only [List.mem_singleton, h, false_and, or_false]

private def discharged (s : State) : Prop := s.2.1 = true
private def table := sharedComposeTermEnum leftEnum rightEnum (fun s (_ : Unit) => s.2.1)
private def source := sharedComposeTermSource left right (fun s (_ : Unit) => discharged s)

private theorem rows : TermCorresponds source table :=
  sharedCompose_termCorresponds left_rows right_rows (fun _ _ => Iff.rfl)

inductive Phase where | wait | serve | done
  deriving DecidableEq

private def ctl : Moore (Action (Sum Unit Unit) Unit) (Sum Unit Bool) Phase where
  move
    | .wait => .cont (.inr ())
    | .serve => .cont (.inl ())
    | .done => .stop ()
  update _ o := match o with
    | .inr false => .wait
    | .inr true => .serve
    | .inl _ => .done

private def start : State := (.right, false, true)
private def released : State := (.free, false, false)
private def served : State := (.left, true, false)
private def cert : List (State × Phase) := [(start, .wait), (released, .serve), (served, .done)]

private def leftHeld : Gate → Bool | .left => true | _ => false
private def rightHeld : Gate → Bool | .right => true | _ => false

private theorem credit : RelyGuarantee left right (fun _ => True)
    (fun g s => s = leftHeld g) (fun g s => s = rightHeld g) where
  pres₁ := by
    intro g s a o g' s' _ _ edge
    obtain ⟨_, eq⟩ := edge
    cases eq
    exact ⟨trivial, rfl⟩
  pres₂ := by
    intro g s a o g' s' _ held edge
    rcases edge with eq | ⟨_, eq⟩
    · cases eq; exact ⟨trivial, held⟩
    · cases eq; exact ⟨trivial, rfl⟩
  stab₁₂ := by
    intro g s₁ s₂ a o g' t _ _ held edge
    obtain ⟨rfl, eq⟩ := edge
    cases eq
    exact held
  stab₂₁ := by
    intro g s₁ s₂ a o g' t _ held _ edge
    rcases edge with eq | ⟨rfl, eq⟩ <;> cases eq <;> exact held

theorem no_double_holding {n t q} (path : TerminalPath source ctl n start .wait t q) :
    ¬ (t.2.1 = true ∧ t.2.2 = true) := by
  obtain ⟨_, l, r⟩ := sharedCompose_relyGuarantee_terminalPath credit path ⟨trivial, rfl, rfl⟩
  rw [l, r]
  cases t.1 with
  | free => exact fun h => Bool.false_ne_true h.1
  | left => exact fun h => Bool.false_ne_true h.2
  | right => exact fun h => Bool.false_ne_true h.1

private def rank (p : State × Phase) : Nat :=
  match p.2 with | .wait => 2 | .serve => 1 | .done => 0

private def supplyB (_ : State) (a : Sum Unit Unit) (o : Sum Unit Bool) (_ : State) : Bool :=
  match a, o with
  | .inl (), _ | .inr (), .inr true => true
  | _, _ => false

private def supplied (_ : State) (a : Sum Unit Unit) (o : Sum Unit Bool) (_ : State) : Prop :=
  a = .inl () ∨ (a = .inr () ∧ o = .inr true)

private theorem supply_exact (s a o t) : supplyB s a o t = true ↔ supplied s a o t := by
  rcases a with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · simp [supplyB, supplied]
  · rcases o with o | b
    · simp [supplyB, supplied]
    · cases b <;> simp [supplyB, supplied]

theorem terminal_certified : certifyTerminalInitial table ctl cert [start] .wait = true := by decide

theorem obligation_certified :
    certifyObligationInitial table ctl cert rank (fun s => s.2.1) supplyB [start] .wait = true := by decide

theorem obligation_sound :
    (∀ k z q, rank (start, .wait) ≤ k →
      ¬ SupplyPath source ctl supplied (fun s => ¬ discharged s) k start .wait z q) ∧
    (∀ n t q d, TerminalPath source ctl n start .wait t q → ctl.move q = .stop d →
      ∃ l r u p, l + r = n ∧ TerminalPath source ctl l start .wait u p ∧ discharged u ∧
        TerminalPath source ctl r u p t q) :=
  certifyObligationInitial_sound rows (discharged := discharged) (fun _ => Iff.rfl)
    supply_exact obligation_certified start List.mem_cons_self

theorem terminal_safe (n : Nat) : TerminalSafe source ctl n start .wait :=
  certifyTerminalInitial_sound rows terminal_certified start (List.mem_cons_self) n

/-- One actual deferral, then release, then service and a truthful stop. -/
theorem serves : TerminalPath source ctl 3 start .wait served .done ∧ discharged served := by
  refine ⟨.next (t := start) (o := .inr false) rfl ⟨Or.inl rfl, rfl⟩
    (.next (t := released) (o := .inr true) rfl ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
      (.next (t := served) (o := .inl ()) rfl ⟨⟨rfl, rfl⟩, rfl⟩ (.here 0 _ _))), rfl⟩

end SharedObligationExamples
end SourceOracle
