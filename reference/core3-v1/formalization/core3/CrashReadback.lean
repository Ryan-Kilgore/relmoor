import ProgressSynthesize

namespace SourceOracle.Contracts.Crash
open Core3 (Moore)
open Synthesis Synthesis.Terminal

inductive Regime where
  | blind | noReadback | readback
  deriving DecidableEq

inductive State where
  | start | cut (did : Bool) | settled (did : Bool) | duplicate
  deriving DecidableEq, Repr

inductive Command where
  | attempt | retry | readback
  deriving DecidableEq, Repr

inductive Obs where
  | reply | timeout | readbackDone | readbackNotDone
  deriving DecidableEq, Repr

inductive Diagnosis where
  | done | notDone | unknown
  deriving DecidableEq, Repr

/-- Each attempted call has quiesced at the reply/cut: no delayed effect from
this attempt can run after the cut. The two pre-effect faults have the same pair. -/
inductive Step (mode : Regime) : State → Command → Obs → State → Prop where
  | beforeSend : Step mode .start .attempt .timeout (.cut false)
  | beforeEffect : Step mode .start .attempt .timeout (.cut false)
  | afterEffect : Step mode .start .attempt .timeout (.cut true)
  | replied : Step mode .start .attempt .reply (.settled true)
  | retryMiss : mode = .blind → Step mode (.cut false) .retry .reply (.settled true)
  | retryHit : mode = .blind → Step mode (.cut true) .retry .reply .duplicate
  | readMiss : mode = .readback → Step mode (.cut false) .readback .readbackNotDone (.settled false)
  | readHit : mode = .readback → Step mode (.cut true) .readback .readbackDone (.settled true)

private def permitted (mode : Regime) (s : State) (a : Command) : Prop :=
  (s = .start ∧ a = .attempt) ∨
  (∃ b, s = .cut b ∧ ((mode = .blind ∧ a = .retry) ∨ (mode = .readback ∧ a = .readback)))

/-- Definite reporting is mandatory in the blind-retry and readback objectives;
the no-readback contract explicitly admits an inconclusive diagnosis at the cut. -/
private def truth (mode : Regime) (s : State) (d : Diagnosis) : Prop :=
  ((s = .cut true ∨ s = .settled true) ∧ d = .done) ∨
  ((s = .cut false ∨ s = .settled false) ∧ d = .notDone) ∨
  ((∃ b, s = .cut b) ∧ mode = .noReadback ∧ d = .unknown)

def source (mode : Regime) : TermSource State Command Obs Diagnosis :=
  ⟨⟨Step mode, permitted mode⟩, truth mode⟩

def table (mode : Regime) : TermEnum State Command Obs Diagnosis where
  successors
    | .start, .attempt => [(.timeout,.cut false),(.timeout,.cut true),(.reply,.settled true)]
    | .cut b, .retry => if mode = .blind then [(.reply, if b then .duplicate else .settled true)] else []
    | .cut b, .readback => if mode = .readback then
        [(if b then .readbackDone else .readbackNotDone,.settled b)] else []
    | _, _ => []
  permitted
    | .start, .attempt => true
    | .cut _, .retry => decide (mode = .blind)
    | .cut _, .readback => decide (mode = .readback)
    | _, _ => false
  terminal
    | .cut _, .unknown => decide (mode = .noReadback)
    | .cut b, .done | .settled b, .done => b
    | .cut b, .notDone | .settled b, .notDone => !b
    | _, _ => false

def states : List State := [.start,.cut false,.cut true,.settled false,.settled true,.duplicate]
def commands : List Command := [.attempt,.retry,.readback]

theorem corresponds (mode : Regime) : TermCorresponds (source mode) (table mode) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s a o t
    constructor
    · intro h
      cases s <;> cases a <;> (try cases ‹Bool›) <;> simp [table] at h
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        exacts [.beforeSend,.afterEffect,.replied]
      all_goals
        obtain ⟨enabled,rfl,rfl⟩ := h
        first | exact .retryMiss enabled | exact .retryHit enabled |
          exact .readMiss enabled | exact .readHit enabled
    · intro h
      cases h <;> simp [table, *]
  · intro s a
    cases s <;> cases a <;> simp [table, source, permitted]
  · intro s d
    cases s <;> cases d <;> (try cases ‹Bool›) <;> simp [table, source, truth]

theorem states_complete (s : State) : s ∈ states := by
  cases s <;> (try cases ‹Bool›) <;> simp [states]

theorem closed (mode : Regime) : ClosedStates (table mode).toEnumeration states commands :=
  fun _ _ _ _ p _ => states_complete p.2

private theorem cut_safe (mode : Regime) {ctl : Moore (Action Command Diagnosis) Obs M}
    {m : M} (h : ∀ n, TerminalSafe (source mode) ctl n .start m) :
    ctl.move m = .cont .attempt ∧ ∀ b n,
      TerminalSafe (source mode) ctl n (.cut b) (ctl.update m .timeout) := by
  have atStart := h 0 _ _ (.here 0 _ _)
  have move : ctl.move m = .cont .attempt := by
    cases hm : ctl.move m with
    | stop d => simp [hm, source, truth] at atStart
    | cont a =>
      rw [hm] at atStart
      have cmd : a = .attempt := by simpa [source, permitted] using atStart.1
      rw [cmd]
  refine ⟨move, fun b n t q tail => h (n+1) t q (.next move ?_ tail)⟩
  cases b
  exacts [.beforeSend,.afterEffect]

/-- The same timeout memory has opposite facts. A blind retry admits a second
substantive effect, and the duplicate state has neither a true report nor a move. -/
theorem blind_no_safe_definite_controller (ctl : Moore (Action Command Diagnosis) Obs M) (m : M) :
    ¬ (∀ n, TerminalSafe (source .blind) ctl n .start m) := by
  intro h
  obtain ⟨_,cut⟩ := cut_safe .blind h
  generalize ctl.update m Obs.timeout = q at cut
  have miss := cut false 0 _ _ (.here 0 _ _)
  have hit := cut true 0 _ _ (.here 0 _ _)
  cases hm : ctl.move q with
  | stop d =>
    rw [hm] at miss hit
    simp [source, truth] at miss hit
    exact Diagnosis.noConfusion (miss.symm.trans hit)
  | cont a =>
    rw [hm] at hit
    have cmd : a = .retry := by simpa [source, permitted] using hit.1
    subst a
    have dup := cut true 1 .duplicate (ctl.update q .reply)
      (.next hm (.retryHit rfl) (.here 0 _ _))
    cases hd : ctl.move (ctl.update q .reply) with
    | stop d => simp [hd, source, truth] at dup
    | cont a =>
      rw [hd] at dup
      simpa [source, permitted] using dup.1

theorem blind_no_definite_finish (ctl : Moore (Action Command Diagnosis) Obs M) (m : M) (k : Nat) :
    ¬ ReachesStop (source .blind) ctl k .start m :=
  fun h => blind_no_safe_definite_controller ctl m (reachesStop_terminalSafe h)

/-- At the shared timeout memory, neither report value alone nor another
command is legal. Silence is not a controller action in this contract. -/
theorem no_readback_forces_unknown {ctl : Moore (Action Command Diagnosis) Obs M} {m : M}
    (safe : ∀ n, TerminalSafe (source .noReadback) ctl n .start m) :
    ctl.move (ctl.update m .timeout) = .stop .unknown := by
  obtain ⟨_,cut⟩ := cut_safe .noReadback safe
  have miss := cut false 0 _ _ (.here 0 _ _)
  have hit := cut true 0 _ _ (.here 0 _ _)
  cases hm : ctl.move (ctl.update m .timeout) with
  | stop d =>
    rw [hm] at miss hit
    cases d <;> simp_all [source, truth]
  | cont a =>
    rw [hm] at hit
    have bad := hit.1
    simp [source, permitted] at bad

def solveReadback := Progress.lfpSynthesize (table .readback) states commands [.done,.notDone] [.start]
def solveNoReadback := Progress.lfpSynthesize (table .noReadback) states commands [.done,.notDone,.unknown] [.start]

private def summary (mode : Regime) (solution : Option (Progress.RankedResult State Command Obs Diagnosis)) :=
  solution.map fun r =>
    let q := r.ctl.update r.b0 .timeout
    (certifyRankInitial (table mode) r.ctl r.cert r.rank [.start] r.b0, r.rank r.b0,
      [r.ctl.move r.b0, r.ctl.move (r.ctl.update r.b0 .reply), r.ctl.move q,
       r.ctl.move (r.ctl.update q .readbackDone), r.ctl.move (r.ctl.update q .readbackNotDone)])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem readback_accepted : summary .readback solveReadback = some
    (true,2,[.cont .attempt,.stop .done,.cont .readback,.stop .done,.stop .notDone]) := by decide

theorem readback_reachesStop :
    ∃ r, solveReadback = some r ∧ ReachesStop (source .readback) r.ctl 2 .start r.b0 := by
  have h := readback_accepted
  cases e : solveReadback with
  | none => simp [summary, e] at h
  | some r =>
    simp only [summary, e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨r, rfl, h.2.1 ▸ certifyRankInitial_sound (corresponds .readback) h.1 _ List.mem_cons_self⟩

set_option maxRecDepth 10000 in
theorem no_readback_accepted : (summary .noReadback solveNoReadback).map
    (fun (ok,k,moves) => (ok,k,moves[2]?)) = some (true,1,some (.stop .unknown)) := by decide

#eval summary .readback solveReadback
#eval (summary .noReadback solveNoReadback).map (fun (ok,k,moves) => (ok,k,moves[2]?))

end SourceOracle.Contracts.Crash
