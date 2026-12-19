import ProbabilityProgress

namespace SourceOracle
open Core3 (Dist Moore NNQ)

/-- Pair the minimizing index with its value, avoiding a second scan of the tail. -/
private def branchArgmin (f : X → NNQ) (xs : List X) (h : xs ≠ []) : Fin xs.length × NNQ :=
  match xs with
  | [] => False.elim (h rfl)
  | [x] => (0, f x)
  | x::y::ys =>
    let (i, v) := branchArgmin f (y::ys) (List.cons_ne_nil y ys)
    let w := f x
    if w ≤ v then (0, w) else (i.succ, v)

def branchMinIdx (f : X → NNQ) (xs : List X) (h : xs ≠ []) : Fin xs.length :=
  (branchArgmin f xs h).1

private theorem branchArgmin_spec (f : X → NNQ) (xs : List X) (h : xs ≠ []) :
    let r := branchArgmin f xs h
    r.2 = branchMin f xs ∧ f xs[r.1] = r.2 := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons y ys =>
      obtain ⟨hv, hi⟩ := ih (List.cons_ne_nil y ys)
      simp only [branchArgmin]
      change _ = (f x).min (branchMin f (y::ys)) ∧ _
      have hm := congrArg ((f x).min) hv
      unfold NNQ.min at hm
      by_cases hc : f x ≤ (branchArgmin f (y::ys) (List.cons_ne_nil y ys)).2
      · simp only [ite_eq_left hc] at hm ⊢
        exact ⟨hm, rfl⟩
      · simp only [ite_eq_right hc] at hm ⊢
        exact ⟨hm, hi⟩

theorem branchMinIdx_spec (f : X → NNQ) (xs : List X) (h : xs ≠ []) :
    f xs[branchMinIdx f xs h] = branchMin f xs :=
  let hr := branchArgmin_spec f xs h
  hr.2.trans hr.1

/-- History is newest first and records the source state and reply of each step.
Given the initial memory and the observation history in `hist : List (S × O)`, the
scheduler can reconstruct the controller's memory and all past actions. Together
with `s`, this is the full-history, full-state adversary; it cannot see the next draw. -/
def RandScheduler (e : SegalaEnum S A O D) :=
  (rem : Nat) → (hist : List (S × O)) → (s : S) → (a : A) →
    (e.branches s a ≠ []) → Dist (Fin (e.branches s a).length)

/-- Replay observations from oldest to newest; the recorded states do not affect memory. -/
def historyMemory (ctl : Moore A O M) (m₀ : M) : List (S × O) → M
  | [] => m₀
  | (_, o)::h => ctl.update (historyMemory ctl m₀ h) o

def evalScheduler (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (σ : RandScheduler e) : Nat → List (S × O) → S → M → NNQ
  | 0, _, s, m => match ctl.move m with
    | .stop d => stopValue payoff e s d
    | .cont _ => NNQ.zero
  | k+1, h, s, m => match ctl.move m with
    | .stop d => stopValue payoff e s d
    | .cont a => if e.permitted s a then
        let row := e.branches s a
        if hn : row ≠ [] then
          (σ (k+1) h s a hn).expect fun i =>
            row[i].expect fun (o,t) =>
              evalScheduler payoff e ctl σ k ((s,o)::h) t (ctl.update m o)
        else NNQ.zero
      else NNQ.zero

def evalSchedulerFrom (init : Dist S) (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (σ : RandScheduler e) (k : Nat) (m : M) : NNQ :=
  init.expect fun s => evalScheduler payoff e ctl σ k [] s m

theorem probReachesPayoff_le_evalScheduler (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (σ : RandScheduler e) (k : Nat) (h : List (S × O))
    (s : S) (m : M) : probReachesPayoff payoff e ctl k s m ≤ evalScheduler payoff e ctl σ k h s m := by
  induction k generalizing h s m with
  | zero => cases ctl.move m <;> exact NNQ.le_refl _
  | succ k ih =>
    cases hm : ctl.move m with
    | stop d => simp only [probReachesPayoff, evalScheduler, hm]; exact NNQ.le_refl _
    | cont a =>
      simp only [probReachesPayoff, evalScheduler, hm]
      split
      · split
        · rename_i hn
          let value := fun (d : Dist (O × S)) =>
            d.expect fun (o,t) => probReachesPayoff payoff e ctl k t (ctl.update m o)
          let q := branchMin value (e.branches s a)
          have hc := (σ (k+1) h s a hn).expect_const q
          apply NNQ.le_trans (NNQ.le_of_eq (NNQ.eq_symm hc))
          apply Dist.expect_le
          intro i _
          exact NNQ.le_trans (branchMin_le value (List.getElem_mem i.isLt))
            (Dist.expect_le fun (_, _) _ => ih ..)
        · rename_i hn
          rw [Decidable.not_not.mp hn]
          exact NNQ.le_refl _
      · exact NNQ.le_refl _

theorem probReachesPayoffFrom_le_evalSchedulerFrom (init : Dist S) (payoff : D → NNQ)
    (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M) (σ : RandScheduler e)
    (k : Nat) (m : M) : probReachesPayoffFrom init payoff e ctl k m ≤
      evalSchedulerFrom init payoff e ctl σ k m :=
  Dist.expect_le fun s _ => probReachesPayoff_le_evalScheduler payoff e ctl σ k [] s m

/-- Deterministic Markov on `(s, memory)` and indexed by remaining horizon, not stationary.
The history argument is used only to recover memory. Ties favor the first index. -/
def greedyScheduler (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (m₀ : M) : RandScheduler e
  | 0, _, _, _, hn => Dist.pure ⟨0,List.length_pos_iff.mpr hn⟩
  | k+1, h, s, a, hn =>
    let m := historyMemory ctl m₀ h
    Dist.pure (branchMinIdx (fun d => d.expect fun (o,t) =>
      probReachesPayoff payoff e ctl k t (ctl.update m o)) (e.branches s a) hn)

theorem evalGreedy_eq (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (m₀ : M) (k : Nat) (h : List (S × O)) (s : S) :
    NNQ.Eq (evalScheduler payoff e ctl (greedyScheduler payoff e ctl m₀) k h s (historyMemory ctl m₀ h))
      (probReachesPayoff payoff e ctl k s (historyMemory ctl m₀ h)) := by
  induction k generalizing h s with
  | zero => cases ctl.move (historyMemory ctl m₀ h) <;> exact NNQ.eq_refl _
  | succ k ih =>
    cases hm : ctl.move (historyMemory ctl m₀ h) with
    | stop d => simp only [evalScheduler, probReachesPayoff, hm]; exact NNQ.eq_refl _
    | cont a =>
      simp only [evalScheduler, probReachesPayoff, hm]
      split
      · split
        · rename_i hn
          simp only [greedyScheduler]
          refine NNQ.eq_trans (Dist.expect_pure ..) ?_
          let F := fun (d : Dist (O × S)) => d.expect fun (o,t) =>
            probReachesPayoff payoff e ctl k t (ctl.update (historyMemory ctl m₀ h) o)
          refine NNQ.eq_trans (b := F (e.branches s a)[branchMinIdx F (e.branches s a) hn])
            (Dist.expect_congr fun (o,t) _ => ih ((s,o)::h) t) ?_
          exact branchMinIdx_spec F (e.branches s a) hn ▸ NNQ.eq_refl _
        · rename_i hn
          rw [Decidable.not_not.mp hn]
          exact NNQ.eq_refl _
      · exact NNQ.eq_refl _

theorem evalGreedy_initial_eq (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (m₀ : M) (k : Nat) (s : S) :
    NNQ.Eq (evalScheduler payoff e ctl (greedyScheduler payoff e ctl m₀) k [] s m₀)
      (probReachesPayoff payoff e ctl k s m₀) := evalGreedy_eq payoff e ctl m₀ k [] s

theorem evalGreedyFrom_eq (init : Dist S) (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (m₀ : M) (k : Nat) :
    NNQ.Eq (evalSchedulerFrom init payoff e ctl (greedyScheduler payoff e ctl m₀) k m₀)
      (probReachesPayoffFrom init payoff e ctl k m₀) :=
  Dist.expect_congr fun s _ => evalGreedy_initial_eq payoff e ctl m₀ k s

end SourceOracle
