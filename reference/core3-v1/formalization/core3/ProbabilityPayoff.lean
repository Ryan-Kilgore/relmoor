import ProbabilityProgress

namespace SourceOracle
open Core3 (Dist Moore NNQ)

/-- The minimizing branch can depend on the payoff. -/
theorem probReachesPayoff_add_le (f g : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (k : Nat) (s : S) (m : M) :
    (probReachesPayoff f e ctl k s m).add (probReachesPayoff g e ctl k s m) ≤
      probReachesPayoff (fun d => (f d).add (g d)) e ctl k s m := by
  have stopCase (s : S) (d : D) : (stopValue f e s d).add (stopValue g e s d) ≤
      stopValue (fun d => (f d).add (g d)) e s d := by
    unfold stopValue
    cases e.terminal s d <;> exact NNQ.le_refl _
  induction k generalizing s m with
  | zero =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · decide
    · exact stopCase ..
  | succ k ih =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · rename_i a
      cases e.permitted s a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · decide
      · let F : O × S → NNQ := fun (o,t) => probReachesPayoff f e ctl k t (ctl.update m o)
        let G : O × S → NNQ := fun (o,t) => probReachesPayoff g e ctl k t (ctl.update m o)
        let H : O × S → NNQ := fun (o,t) => probReachesPayoff (fun d => (f d).add (g d)) e ctl k t (ctl.update m o)
        let row := e.branches s a
        change (branchMin (fun d => d.expect F) row).add (branchMin (fun d => d.expect G) row) ≤
          branchMin (fun d => d.expect H) row
        cases row with
        | nil => exact NNQ.zero_le _
        | cons d ds =>
          apply (le_branchMin_iff _ (List.cons_ne_nil d ds) _).mpr
          intro b hb
          exact NNQ.le_trans (NNQ.add_le_add (branchMin_le _ hb) (branchMin_le _ hb))
            (NNQ.le_trans (NNQ.le_of_eq (NNQ.eq_symm (b.expect_add F G)))
              (Dist.expect_le (fun (_,_) _ => ih ..)))
    · exact stopCase ..

/-- The row is either unavailable or purely stochastic: no scheduler choice. -/
def AtMostOneBranch (e : SegalaEnum S A O D) : Prop :=
  ∀ s a, e.branches s a = [] ∨ ∃ d, e.branches s a = [d]

theorem probReachesPayoff_add_of_single (f g : D → NNQ) {e : SegalaEnum S A O D}
    (single : AtMostOneBranch e) (ctl : Moore (Action A D) O M) (k : Nat) (s : S) (m : M) :
    NNQ.Eq (probReachesPayoff (fun d => (f d).add (g d)) e ctl k s m)
      ((probReachesPayoff f e ctl k s m).add (probReachesPayoff g e ctl k s m)) := by
  have stopCase (s : S) (d : D) : NNQ.Eq (stopValue (fun d => (f d).add (g d)) e s d)
      ((stopValue f e s d).add (stopValue g e s d)) := by
    unfold stopValue
    cases e.terminal s d <;> exact NNQ.eq_refl _
  induction k generalizing s m with
  | zero =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · decide
    · exact stopCase ..
  | succ k ih =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · rename_i a
      cases e.permitted s a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · decide
      · rcases single s a with hn | ⟨d,hd⟩
        · rw [hn]
          exact NNQ.eq_symm (NNQ.add_zero NNQ.zero)
        · simp only [hd, branchMin]
          exact NNQ.eq_trans (d.expect_congr (fun (_,_) _ => ih ..)) (d.expect_add ..)
    · exact stopCase ..

theorem probReachesPayoffFrom_add_of_single (init : Dist S) (f g : D → NNQ) {e : SegalaEnum S A O D}
    (single : AtMostOneBranch e) (ctl : Moore (Action A D) O M) (k : Nat) (m : M) :
    NNQ.Eq (probReachesPayoffFrom init (fun d => (f d).add (g d)) e ctl k m)
      ((probReachesPayoffFrom init f e ctl k m).add (probReachesPayoffFrom init g e ctl k m)) :=
  NNQ.eq_trans (Dist.expect_congr fun s _ => probReachesPayoff_add_of_single f g single ctl k s m)
    (init.expect_add ..)

theorem probReachesPayoffFrom_add_le (init : Dist S) (f g : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (k : Nat) (m : M) :
    (probReachesPayoffFrom init f e ctl k m).add (probReachesPayoffFrom init g e ctl k m) ≤
      probReachesPayoffFrom init (fun d => (f d).add (g d)) e ctl k m :=
  NNQ.le_trans (NNQ.le_of_eq (NNQ.eq_symm (init.expect_add ..)))
    (Dist.expect_le fun s _ => probReachesPayoff_add_le f g e ctl k s m)

theorem bool_stopWith_add_le (e : SegalaEnum S A O Bool) (ctl : Moore (Action A Bool) O M)
    (k : Nat) (s : S) (m : M) :
    (probReachesStopWith false e ctl k s m).add (probReachesStopWith true e ctl k s m) ≤
      probReachesStop e ctl k s m := by
  have h : (fun d => (reportPayoff false d).add (reportPayoff true d)) = fun _ => NNQ.one := by
    funext d; cases d <;> rfl
  simpa only [probReachesStopWith, probReachesStop, ← h] using
    probReachesPayoff_add_le (reportPayoff false) (reportPayoff true) e ctl k s m

end SourceOracle
