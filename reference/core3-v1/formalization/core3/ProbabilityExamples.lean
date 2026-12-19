import ProbabilitySupport
import ProbabilityPayoff
import TerminalExamples

namespace SourceOracle.Synthesis.Terminal.Examples
open Core3 (Dist Moore NNQ)

private def tenth (n : Nat) : NNQ := ⟨n,10,by decide⟩

def escalationDist (high : Bool) : Dist (Observation × State) where
  atoms := [((.handoff,.escalated),tenth (if high then 9 else 1)),
    ((.handoff,.failedHandoff),tenth (if high then 1 else 9))]
  total := by cases high <;> decide

def escalationKernel (high : Bool) : SegalaEnum State Command Observation Diagnosis where
  branches
    | .committed, .escalate | .notRun, .escalate => [escalationDist high]
    | s, a => (plant true).successors s a |>.map Dist.pure
  permitted := (plant true).permitted
  terminal := (plant true).terminal

theorem escalation_erasure (high : Bool) : (escalationKernel high).toTermEnum = plant true := by
  have rows : (escalationKernel high).toTermEnum.successors = (plant true).successors := by
    funext s a
    cases high <;> cases s <;> cases a <;> rfl
  cases he : (plant true) with
  | mk en term =>
    cases en
    simp only [he] at rows
    simp only [SegalaEnum.toTermEnum, escalationKernel, he] at rows ⊢
    rw [rows]

def escalationCtl : Moore (Action Command Diagnosis) Observation Bool :=
  ⟨fun done => if done then .stop .escalated else .cont .escalate, fun _ _ => true⟩

private def escalationValue (high : Bool) : NNQ :=
  probReachesStop (escalationKernel high) escalationCtl 1 .committed false

theorem escalation_not_sure (high : Bool) : ¬ ReachesStop (source true) escalationCtl 1 .committed false := by
  have hc : TermCorresponds (source true) (escalationKernel high).toTermEnum :=
    escalation_erasure high ▸ exact_rows true
  intro h
  have he : NNQ.Eq (escalationValue high) NNQ.one := (probReachesStop_eq_one_iff hc ..).mpr h
  cases high
  · exact (by decide : ¬ NNQ.Eq (escalationValue false) NNQ.one) he
  · exact (by decide : ¬ NNQ.Eq (escalationValue true) NNQ.one) he

private def threshold : NNQ := ⟨4,5,by decide⟩

theorem escalation_threshold :
    NNQ.Eq (escalationValue true) (tenth 9) ∧ NNQ.Eq (escalationValue false) (tenth 1) ∧
    escalationValue false < escalationValue true ∧
    threshold ≤ escalationValue true ∧ escalationValue false < threshold := by decide

private def thresholdSummary (high : Bool) : Nat × Nat × Bool :=
  let v := escalationValue high
  let r := v.reduce
  (r.num,r.den,decide (threshold ≤ v))

#eval (thresholdSummary true, thresholdSummary false)

/-- Splitting the same support into Dirac branches gives the scheduler a sure failure. -/
theorem escalation_grouping_matters :
    NNQ.zero < escalationValue false ∧
    NNQ.Eq (probReachesStop (SegalaEnum.ofTermEnum (plant true)) escalationCtl 1 .committed false)
      NNQ.zero := by decide

end SourceOracle.Synthesis.Terminal.Examples

namespace SourceOracle
open Core3 (Dist Moore NNQ)

private def splitReports : SegalaEnum Bool Unit Bool Bool where
  branches _ _ := [Dist.pure (false,false),Dist.pure (true,true)]
  permitted _ _ := true
  terminal s d := s == d

private def splitCtl : Moore (Action Unit Bool) Bool (Option Bool) :=
  ⟨fun m => match m with | none => .cont () | some b => .stop b, fun _ b => some b⟩

/-- Minimizing the two disjoint report events separately need not give a law. -/
theorem stopWith_not_additive :
    NNQ.Eq (probReachesStopWith false splitReports splitCtl 1 false none) NNQ.zero ∧
    NNQ.Eq (probReachesStopWith true splitReports splitCtl 1 false none) NNQ.zero ∧
    NNQ.Eq (probReachesStop splitReports splitCtl 1 false none) NNQ.one := by decide

end SourceOracle
