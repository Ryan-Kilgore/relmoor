import TerminalAntichainSynthesize

namespace SourceOracle.Synthesis.Terminal.Examples

inductive State where
  | before | committed | notRun | escalated | failedHandoff
  deriving DecidableEq, Repr

inductive Command where
  | attempt | escalate
  deriving DecidableEq, Repr

inductive Observation where
  | cut | handoff
  deriving DecidableEq, Repr

inductive Diagnosis where
  | committed | notRun | unknown | escalated
  deriving DecidableEq, Repr

/-- The cut reveals neither whether the operation committed nor whether it ran. -/
inductive Step : State → Command → Observation → State → Prop where
  | committed : Step .before .attempt .cut .committed
  | notRun : Step .before .attempt .cut .notRun
  | committedEscalated : Step .committed .escalate .handoff .escalated
  | committedFailed : Step .committed .escalate .handoff .failedHandoff
  | notRunEscalated : Step .notRun .escalate .handoff .escalated
  | notRunFailed : Step .notRun .escalate .handoff .failedHandoff

/-- Unknown is truthful at both cut outcomes; the specific reports are distinct. -/
inductive Truth : State → Diagnosis → Prop where
  | committed : Truth .committed .committed
  | notRun : Truth .notRun .notRun
  | unknownCommitted : Truth .committed .unknown
  | unknownNotRun : Truth .notRun .unknown
  | escalated : Truth .escalated .escalated
  | escalatedUnknown : Truth .escalated .unknown

def source (allowEscalate : Bool) : TermSource State Command Observation Diagnosis where
  step := Step
  permitted s a := (s = .before ∧ a = .attempt) ∨
    (allowEscalate = true ∧ (s = .committed ∨ s = .notRun) ∧ a = .escalate)
  terminal s d := Truth s d ∧ (allowEscalate = true ↔ s = .escalated)

def plant (allowEscalate : Bool) : TermEnum State Command Observation Diagnosis where
  successors
    | .before, .attempt => [(.cut, .committed), (.cut, .notRun)]
    | .committed, .escalate => [(.handoff, .escalated), (.handoff, .failedHandoff)]
    | .notRun, .escalate => [(.handoff, .escalated), (.handoff, .failedHandoff)]
    | _, _ => []
  permitted
    | .before, .attempt => true
    | .committed, .escalate => allowEscalate
    | .notRun, .escalate => allowEscalate
    | _, _ => false
  terminal
    | .committed, .committed => !allowEscalate
    | .notRun, .notRun => !allowEscalate
    | .committed, .unknown => !allowEscalate
    | .notRun, .unknown => !allowEscalate
    | .escalated, .escalated => allowEscalate
    | .escalated, .unknown => allowEscalate
    | _, _ => false

def states : List State := [.before, .committed, .notRun, .escalated, .failedHandoff]
def commands : List Command := [.attempt, .escalate]
def diagnoses : List Diagnosis := [.committed, .notRun, .unknown]
def escalationReports : List Diagnosis := [.unknown, .escalated]
def ambiguous : List State := [.committed, .notRun]

theorem exact_rows (allowEscalate : Bool) : TermCorresponds (source allowEscalate) (plant allowEscalate) := by
  constructor
  · constructor
    · intro s a o t
      cases s <;> cases a <;> cases o <;> cases t <;>
        simp only [plant, source, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;>
        constructor <;> intro h <;> try cases h <;> simp_all
      all_goals constructor
    · intro s a
      cases s <;> cases a <;> cases allowEscalate <;> simp [plant, source]
  · intro s d
    cases s <;> cases d <;> cases allowEscalate <;> simp [source,plant] <;>
      first | constructor | (intro h; cases h)

theorem closed_states (allowEscalate : Bool) :
    ClosedStates (plant allowEscalate).toEnumeration states commands := by
  intro s _ a _ p hp
  cases s <;> cases a <;> simp_all [plant, states] <;> rcases hp with h | h <;> simp_all

theorem cut_rows : Step .before .attempt .cut .committed ∧
    Step .before .attempt .cut .notRun ∧
    Truth .committed .unknown ∧ Truth .notRun .unknown ∧
    ¬ Truth .committed .notRun ∧ ¬ Truth .notRun .committed := by
  exact ⟨.committed, .notRun, .unknownCommitted, .unknownNotRun,
    (fun h => by cases h), (fun h => by cases h)⟩

/-- Depth zero already rules out a further physical command in either cut world. -/
theorem ambiguous_forces_unknown {M : Type*}
    (ctl : Core3.Moore (Action Command Diagnosis) Observation M) (m : M)
    (hc : TerminalSafe (source false) ctl 0 .committed m)
    (hn : TerminalSafe (source false) ctl 0 .notRun m) :
    ctl.move m = .stop .unknown := by
  have c := hc State.committed m (.here 0 State.committed m)
  have n := hn State.notRun m (.here 0 State.notRun m)
  cases h : ctl.move m with
  | cont a =>
    rw [h] at c
    cases a <;> simp [source, Ready] at c
  | stop d =>
    rw [h] at c n
    cases d with
    | committed => cases n.1
    | notRun => cases c.1
    | unknown => rfl
    | escalated => cases c.1

def summary (e : TermEnum State Command Observation Diagnosis) (ds : List Diagnosis)
    (initial : List State) : Option Bool := do
  let r ← synthesize e states commands ds initial
  some (certifyTerminalInitial e r.ctl r.cert initial r.b0)

#eval summary (plant false) diagnoses [.before]
#eval summary (plant false) [] [.before]
#eval summary (plant false) [.committed, .notRun] [.before]
#eval summary (plant true) escalationReports [.before]

theorem crash_synthesizes_and_certifies :
    summary (plant false) diagnoses [.before] = some true := by decide

theorem selected_cut_report :
    (synthesize (plant false) states commands diagnoses [.before]).map
      (fun r => r.ctl.move (r.ctl.update r.b0 .cut)) = some (.stop .unknown) := by decide

theorem crash_antichain_certifies :
    ((Antichain.solve (plant false) states commands diagnoses [.before]).map fun r =>
      certifyTerminalInitial (plant false) r.ctl r.cert [.before] r.b0) = some true := by decide

theorem untruthful_certificate_rejected :
    certifyTerminalInitial (plant false) (⟨fun _ => .stop .committed,fun _ _ => ()⟩ :
      Core3.Moore (Action Command Diagnosis) Observation Unit)
      [(.committed,()),(.notRun,())] ambiguous () = false := by decide

theorem no_empty_or_lossy_report :
    summary (plant false) [] [.before] = none ∧
    summary (plant false) [.committed, .notRun] [.before] = none := by decide

/-- The report is truthful at a successful handoff, but this physical
escalation also admits a failed handoff with no truthful terminal report. -/
theorem unreliable_escalation_fails :
    Diagnosis.unknown ∈ escalationReports ∧ (source true).terminal .escalated .unknown ∧
    Step .committed .escalate .handoff .failedHandoff ∧
    Step .notRun .escalate .handoff .failedHandoff ∧
    summary (plant true) escalationReports [.before] = none := by
  exact ⟨by decide, ⟨.escalatedUnknown, by simp⟩, .committedFailed, .notRunFailed, by decide⟩

/-- Failure is not specific to the belief-list memory chosen by synthesis. -/
theorem no_safe_policy_when_rejected {M : Type*} {allowEscalate : Bool} {ds : List Diagnosis}
    (rejected : summary (plant allowEscalate) ds [.before] = none)
    (ctl : Core3.Moore (Action Command Diagnosis) Observation M) (m : M)
    (menu : ∀ q, match ctl.move q with | .cont a => a ∈ commands | .stop d => d ∈ ds) :
    ¬ (∀ n, TerminalSafe (source allowEscalate) ctl n .before m) := by
  intro safe
  have atStart {s : State} (hs : s ∈ [State.before]) : s = .before := List.mem_singleton.mp hs
  obtain ⟨r,hr⟩ := synthesize_complete (diags := ds) (exact_rows allowEscalate) (closed_states allowEscalate)
    ctl (fun q => by
      have h := menu q
      cases eq : ctl.move q <;> simpa only [eq] using h) m (initial := [.before]) (by decide)
    (fun _ hs => by rw [atStart hs]; decide)
    (fun _ hs n => by rw [atStart hs]; exact safe n)
  simp [summary,hr] at rejected

end SourceOracle.Synthesis.Terminal.Examples
