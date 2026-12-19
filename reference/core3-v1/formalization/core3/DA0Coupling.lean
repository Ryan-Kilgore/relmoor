import DA0Probability
import ProbGameMap

namespace Core3.DA0
open SourceOracle SourceOracle.Synthesis.Terminal

/-- The same rank-one controller forces incompatible false-report masses. -/
theorem da3_no_probGameMap_AB :
    ¬ ∃ f : ProbGameMap da0Segala da0Segala,
      f.IdentityLens ∧ Nonempty (Coupling f.R initA initB) := by
  rintro ⟨f,identity,⟨γ⟩⟩
  have h := probGameMap_from_le f γ (reportPayoff false) (reportPayoff false)
    (fun d => by rw [identity.2.2 d]; exact NNQ.le_refl _) progressResult.ctl 1 progressResult.b0
  rw [probReachesPayoffFrom_identityLens identity] at h
  have bad : (⟨449,850,by decide⟩ : NNQ) ≤ ⟨311,670,by decide⟩ :=
    NNQ.le_trans (NNQ.le_of_eq (NNQ.eq_symm progress_report_split.2.1))
      (NNQ.le_trans h (NNQ.le_of_eq progress_report_split.2.2.2))
  exact (by decide : ¬ (⟨449,850,by decide⟩ : NNQ) ≤ ⟨311,670,by decide⟩) bad

/-- The reverse direction fails on the true report, not on the false report. -/
theorem da3_no_probGameMap_BA :
    ¬ ∃ f : ProbGameMap da0Segala da0Segala,
      f.IdentityLens ∧ Nonempty (Coupling f.R initB initA) := by
  rintro ⟨f,identity,⟨γ⟩⟩
  have h := probGameMap_from_le f γ (reportPayoff true) (reportPayoff true)
    (fun d => by rw [identity.2.2 d]; exact NNQ.le_refl _) progressResult.ctl 1 progressResult.b0
  rw [probReachesPayoffFrom_identityLens identity] at h
  have bad : rateB ≤ rateA := NNQ.le_trans (NNQ.le_of_eq (NNQ.eq_symm progress_report_split.2.2.1))
    (NNQ.le_trans h (NNQ.le_of_eq progress_report_split.1))
  exact (by decide : ¬ rateB ≤ rateA) bad

end Core3.DA0
