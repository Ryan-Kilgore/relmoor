import Progress
import Synthesis

namespace SourceOracle.Contracts.CrashReadbackRace
open Core3 (Moore)
open Synthesis

inductive State where
  | waiting (did inFlight : Bool)
  | settled (did : Bool)
  deriving DecidableEq, Repr

inductive Obs where
  | readbackDone | readbackNotDone
  deriving DecidableEq, Repr

inductive Diagnosis where
  | done | notDone | unknown
  deriving DecidableEq, Repr

/-- `()` is readback. The read sees the old durable bit. An outstanding
write can resolve after that observation but before the report cut. -/
inductive Step : State → Unit → Obs → State → Prop where
  | done : Step (.waiting true flight) () .readbackDone (.settled true)
  | notDone : Step (.waiting false flight) () .readbackNotDone (.settled false)
  | lateWrite : Step (.waiting false true) () .readbackNotDone (.settled true)

private def permitted : State → Prop
  | .waiting .. => True
  | .settled _ => False

private def truth : State → Diagnosis → Prop
  | .settled true, .done | .settled false, .notDone | .settled _, .unknown => True
  | _, _ => False

def source : TermSource State Unit Obs Diagnosis := ⟨⟨Step,fun s _ => permitted s⟩,truth⟩

def table : TermEnum State Unit Obs Diagnosis where
  successors
    | .waiting true _, _ => [(.readbackDone,.settled true)]
    | .waiting false false, _ => [(.readbackNotDone,.settled false)]
    | .waiting false true, _ => [(.readbackNotDone,.settled false),(.readbackNotDone,.settled true)]
    | .settled _, _ => []
  permitted s _ := match s with | .waiting .. => true | .settled _ => false
  terminal
    | .settled true, .done | .settled false, .notDone | .settled _, .unknown => true
    | _, _ => false

theorem corresponds : TermCorresponds source table := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s a o t
    constructor
    · intro h
      cases a
      cases s with
      | settled => cases h
      | waiting did flight =>
        cases did <;> cases flight <;> simp [table] at h
        · obtain ⟨rfl,rfl⟩ := h
          exact .notDone
        · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact .notDone
          · exact .lateWrite
        · obtain ⟨rfl,rfl⟩ := h
          exact .done
        · obtain ⟨rfl,rfl⟩ := h
          exact .done
    · intro h
      cases h <;> (try cases ‹Bool›) <;> simp [table]
  · intro s a
    cases s <;> simp [source,table,permitted]
  · intro s d
    cases s <;> cases d <;> (try cases ‹Bool›) <;> simp [source,table,truth]

def states : List State := [.waiting false false,.waiting false true,.waiting true false,
  .waiting true true,.settled false,.settled true]

theorem closed : ClosedStates table.toEnumeration states [()] := by
  intro _ _ _ _ p _
  cases p.2 <;> cases ‹Bool› <;> (try cases ‹Bool›) <;> simp [states]

def controller (quiescent : Bool) : Moore (Action Unit Diagnosis) Obs (Option Diagnosis) where
  move
    | none => .cont ()
    | some d => .stop d
  update _
    | .readbackDone => some .done
    | .readbackNotDone => some (if quiescent then .notDone else .unknown)

theorem quiescent_definite (did : Bool) :
    ReachesStop source (controller true) 1 (.waiting did false) none := by
  cases did
  · refine .cont rfl ⟨trivial,_,_,Step.notDone⟩ ?_
    intro _ _ edge
    change Step _ _ _ _ at edge
    cases edge
    exact .stop rfl trivial
  · refine .cont rfl ⟨trivial,_,_,Step.done⟩ ?_
    intro _ _ edge
    change Step _ _ _ _ at edge
    cases edge
    exact .stop rfl trivial

theorem conservative_reachesStop (did flight : Bool) :
    ReachesStop source (controller false) 1 (.waiting did flight) none := by
  refine .cont rfl ⟨trivial,?_⟩ ?_
  · cases did
    · exact ⟨_,_,Step.notDone⟩
    · exact ⟨_,_,Step.done⟩
  · intro _ _ edge
    change Step _ _ _ _ at edge
    cases edge <;> exact .stop rfl trivial

/-- All controllers see the same observation on both actual branches. The
reported fact concerns the final effect, not the snapshot at the read. -/
theorem negative_forces_unknown (ctl : Moore (Action Unit Diagnosis) Obs M) (q : M)
    (safe : TerminalSafe source ctl 1 (.waiting false true) q) :
    ctl.move (ctl.update q .readbackNotDone) = .stop .unknown := by
  have move : ctl.move q = .cont () := by
    have root := safe _ _ (.here 1 _ _)
    cases hm : ctl.move q with
    | stop d => rw [hm] at root; exact False.elim root
    | cont a => cases a; rfl
  have no := safe _ _ (.next move Step.notDone (.here 0 _ _))
  have yes := safe _ _ (.next move Step.lateWrite (.here 0 _ _))
  cases hm : ctl.move (ctl.update q .readbackNotDone) with
  | cont a => rw [hm] at no; exact False.elim no.1
  | stop d =>
    rw [hm] at no yes
    cases d
    · exact False.elim no
    · exact False.elim yes
    · rfl

theorem race_no_definite (ctl : Moore (Action Unit Diagnosis) Obs M) (q : M)
    (run : ReachesStop source ctl k (.waiting false true) q) :
    ctl.move (ctl.update q .readbackNotDone) = .stop .unknown :=
  negative_forces_unknown ctl q (reachesStop_terminalSafe run 1)

end SourceOracle.Contracts.CrashReadbackRace
