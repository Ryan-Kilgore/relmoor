import ProjectedController
import CrashBoundary
import Obligation

namespace SourceOracle
namespace ProjectedCrashExamples
open Core3 (Moore)

inductive Gate where | free | left | right
  deriving DecidableEq

-- The two durable bits are independently mutable.  The classifier rejects
-- the fourth bit pattern rather than making exclusion true by construction.
abbrev Durable := Bool × Bool
abbrev State := Durable × Bool × Bool
abbrev Cmd := Bool ⊕ Bool
abbrev Obs := Option (Bool ⊕ Bool)

def classify : Durable → Option Gate
  | (false, false) => some .free
  | (true, false) => some .left
  | (false, true) => some .right
  | (true, true) => none

private abbrev valid (d : Durable) : Prop := ¬ (d.1 = true ∧ d.2 = true)

-- true acquires and false releases.  Removing only the guard gives the
-- countermodel below, with exactly the same bit-setting operation.
private def changeClaim (guarded left acquire : Bool) (d : Durable) : Durable :=
  if left then
    (if acquire && guarded && d.2 then d.1 else acquire, d.2)
  else
    (d.1, if acquire && guarded && d.1 then d.2 else acquire)

private theorem guarded_claim_valid (left acquire : Bool) (d : Durable) :
    valid d → valid (changeClaim true left acquire d) := by
  rcases d with ⟨l,r⟩
  cases left <;> cases acquire <;> cases l <;> cases r <;> decide

private def own (left : Bool) (d : Durable) : Bool := if left then d.1 else d.2

private def peer (guarded left : Bool) : Source (Durable × Bool) Bool Bool where
  step s a o t :=
    let d := changeClaim guarded left a s.1
    (o, t) = (own left d, d, own left d)
  permitted _ _ := True

private def peerEnum (guarded left : Bool) : Enumeration (Durable × Bool) Bool Bool where
  successors s a :=
    let d := changeClaim guarded left a s.1
    [(own left d, d, own left d)]
  permitted _ _ := true

private theorem peer_rows (guarded left : Bool) :
    Corresponds (peer guarded left) (peerEnum guarded left) :=
  ⟨fun _ _ _ _ => List.mem_singleton, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

private abbrev discharge (s : State) : Prop := s.1.1 = true ∨ s.1.2 = true
private abbrev truthful (s : State) (d : Bool) : Prop :=
  valid s.1 ∧ discharge s ∧ s.1.2 = d
private def reset : Bool × Bool := (false, false)
private def source : TermSource State Cmd Obs Bool :=
  envCrashTermSource
    (sharedComposeTermSource (peer true true) (peer true false) truthful) reset
private def table : TermEnum State Cmd Obs Bool :=
  envCrashTermEnum
    (sharedComposeTermEnum (peerEnum true true) (peerEnum true false)
      (fun s d => decide (truthful s d))) reset

private theorem rows : TermCorresponds source table :=
  envCrash_termCorresponds
    ⟨sharedCompose_corresponds (peer_rows true true) (peer_rows true false),
      fun _ _ => decide_eq_true_iff⟩ reset

inductive Phase where | left | tick | right | done
  deriving DecidableEq

private def left : Moore Bool (Option Bool) Bool where
  move _ := true
  update b o := o.getD b

private def right : Moore Bool Bool Bool where
  move _ := true
  update _ o := o

private def sched : Moore (Action Bool Bool) Unit Phase where
  move | .left | .tick => .cont false | .right => .cont true | .done => .stop false
  update p _ := match p with | .left => .tick | .tick => .right | .right | .done => .done

-- A crash is delivered as a missing left observation; it is never a command.
-- Both projected peers still receive only their own normal observations.
private def projected : Moore (Action Cmd Bool) Obs (Bool × Bool × Phase) :=
  (projectedTermController left right sched).map
    id
    (fun _ o => match o with
      | none => .inl none
      | some (.inl b) => .inl (some b)
      | some (.inr b) => .inr b)

-- The blind scheduler makes its three planned ticks.  If every response was
-- a crash, neither peer has observed a successful claim; keep retrying the
-- left peer rather than stopping without the durable milestone.
private def ctl : Moore (Action Cmd Bool) Obs (Bool × Bool × Phase) where
  move m :=
    if m.2.2 = .done then
      if m.1 || m.2.1 then .stop m.2.1 else .cont (.inl true)
    else projected.move m
  update := projected.update

private def start : State := ((false, false), false, false)
private def cached : State := ((true, false), true, false)
private def cleared : State := ((true, false), false, false)
private def rightHeld : State := ((false, true), false, true)
private def initialMode : Bool × Bool × Phase := (false, false, .left)

-- Every row includes the environment's crash alternative, including crashes
-- before either acquisition and on the final right command.
private def cert : List (State × (Bool × Bool × Phase)) :=
  [(start, initialMode),
   (cached, true, false, .tick), (start, false, false, .tick),
   (cached, true, false, .right), (cleared, true, false, .right),
   (start, false, false, .right),
   (cached, true, false, .done), (cleared, true, false, .done),
   (rightHeld, false, true, .done), (start, false, false, .done)]

private def rank (p : State × (Bool × Bool × Phase)) : Nat :=
  if discharge p.1 then 0 else
    match p.2.2.2 with | .left => 3 | .tick => 2 | .right | .done => 1
private def supplyB (_ : State) (_ : Cmd) (o : Obs) (_ : State) : Bool := o.isSome
private def supplied (_ : State) (_ : Cmd) (o : Obs) (_ : State) : Prop := ∃ x, o = some x

theorem terminal_certified : certifyTerminalInitial table ctl cert [start] initialMode = true := by decide

theorem terminal_safe (n : Nat) : TerminalSafe source ctl n start initialMode :=
  certifyTerminalInitial_sound rows terminal_certified start List.mem_cons_self n

theorem obligation_certified :
    certifyObligationInitial table ctl cert rank (fun s => decide (discharge s))
      supplyB [start] initialMode = true := by decide

/-- Initially no claim is held.  A normal supplied claim discharges the
obligation; a crash on the same command does not. -/
theorem obligation_starts_pending :
    ¬ discharge start ∧ rank (start, initialMode) = 3 ∧
    source.step start (.inl true) (some (.inl true)) cached ∧
    supplied start (.inl true) (some (.inl true)) cached ∧ discharge cached ∧
    source.step start (.inl true) none start ∧
    ¬ supplied start (.inl true) none start :=
  ⟨by decide, rfl, ⟨rfl, rfl⟩, ⟨_, rfl⟩, by decide, rfl, by simp [supplied]⟩

theorem obligation_sound :
    (∀ k z q, rank (start, initialMode) ≤ k →
      ¬ SupplyPath source ctl supplied (fun s => ¬ discharge s) k start initialMode z q) ∧
    (∀ n t q d, TerminalPath source ctl n start initialMode t q → ctl.move q = .stop d →
      ∃ l r u p, l + r = n ∧ TerminalPath source ctl l start initialMode u p ∧ discharge u ∧
        TerminalPath source ctl r u p t q) :=
  certifyObligationInitial_sound rows (discharged := discharge) (fun _ => decide_eq_true_iff)
    (fun _ _ o _ => by cases o <;> simp [supplyB, supplied])
    obligation_certified start List.mem_cons_self

theorem durable_exclusion {c : Moore (Action Cmd Bool) Obs M} {n m t q}
    (path : TerminalPath source c n start m t q) :
    ¬ (t.1.1 = true ∧ t.1.2 = true) := by
  refine envCrash_durable_invariant_terminalPath (I := valid) reset ?_ path (by decide)
  intro s a o t edge h
  cases a <;> cases o
  · rw [congrArg (fun p : Bool × Durable × Bool => p.2.1) edge.1]
    exact guarded_claim_valid true _ _ h
  · exact False.elim edge
  · exact False.elim edge
  · rw [congrArg (fun p : Bool × Durable × Bool => p.2.1) edge.1]
    exact guarded_claim_valid false _ _ h

/-- Two ordinary acquisitions violate exclusion when only the guard is removed. -/
theorem unguarded_two_claims :
    (sharedComposeSource (peer false true) (peer false false)).step
      start (.inl true) (.inl true) cached ∧
    (sharedComposeSource (peer false true) (peer false false)).step
      cached (.inr true) (.inr true) ((true, true), true, true) ∧
    (((true, true) : Durable).1 = true ∧ ((true, true) : Durable).2 = true) ∧
    classify (true, true) = none :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

private def unguardedController : Moore Cmd (Bool ⊕ Bool) Bool where
  move b := if b then .inr true else .inl true
  update _ _ := true

theorem unguarded_path :
    Path (sharedComposeSource (peer false true) (peer false false)) unguardedController
      2 start false ((true, true), true, true) true :=
  .next (t := cached) (o := .inl true) ⟨rfl, rfl⟩
    (.next (t := ((true, true), true, true)) (o := .inr true) ⟨rfl, rfl⟩ (.here 0 _ _))

/-- A release actually removes the durable claim. -/
theorem release_changes_durable :
    (sharedComposeSource (peer true true) (peer true false)).step
      cached (.inl false) (.inl false) start ∧
    classify cached.1 = some .left ∧ classify start.1 = some .free :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The environment crashes on an ordinary acquire command, clears a true
cache, and the right peer then observes that the durable left claim remains. -/
theorem clears_cache_then_stops :
    TerminalPath source ctl 3 start initialMode cleared (true, false, .done) ∧
      ctl.move (true, false, .done) = .stop false ∧ truthful cleared false :=
  ⟨.next (t := cached) (o := some (.inl true)) rfl ⟨rfl, rfl⟩
    (.next (t := cleared) (o := none) rfl rfl
      (.next (t := cleared) (o := some (.inr false)) rfl ⟨rfl, rfl⟩ (.here 0 _ _))),
    rfl, by decide⟩

end ProjectedCrashExamples
end SourceOracle
