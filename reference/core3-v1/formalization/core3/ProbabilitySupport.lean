import ProbabilityProgress

namespace SourceOracle
open Core3 (Dist Moore NNQ)

private theorem reachesStop_stop_iff {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {k : Nat} {s : S} {m : M} {d : D} (hm : ctl.move m = .stop d) :
    ReachesStop src ctl k s m ↔ src.terminal s d := by
  refine ⟨?_, ReachesStop.stop hm⟩
  intro h
  cases h with
  | stop he ht => cases Action.stop.inj (hm.symm.trans he); exact ht
  | cont he => cases hm.symm.trans he

private theorem reachesStop_zero_cont {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {s : S} {m : M} {a : A} (hm : ctl.move m = .cont a) : ¬ ReachesStop src ctl 0 s m := by
  intro h
  cases h with
  | stop he => cases hm.symm.trans he

private theorem reachesStop_succ_cont_iff {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {k : Nat} {s : S} {m : M} {a : A} (hm : ctl.move m = .cont a) :
    ReachesStop src ctl (k+1) s m ↔ Ready src.toSource s a ∧
      ∀ o t, src.step s a o t → ReachesStop src ctl k t (ctl.update m o) := by
  refine ⟨?_, fun ⟨hr,h⟩ => .cont hm hr h⟩
  intro h
  cases h with
  | stop he => cases hm.symm.trans he
  | cont he hr h => cases Action.cont.inj (hm.symm.trans he); exact ⟨hr,h⟩

private theorem prob_stop_at_stop {e : SegalaEnum S A O D} {ctl : Moore (Action A D) O M}
    {k : Nat} {s : S} {m : M} {d : D} (hm : ctl.move m = .stop d) :
    probReachesStop e ctl k s m = if e.terminal s d then NNQ.one else NNQ.zero := by
  cases k <;> simp only [probReachesStop, probReachesPayoff, hm, stopValue]

private theorem branchMin_eq_one_iff {f : X → NNQ} {xs : List X} (hn : xs ≠ [])
    (hb : ∀ x ∈ xs, f x ≤ NNQ.one) :
    NNQ.Eq (branchMin f xs) NNQ.one ↔ ∀ x ∈ xs, NNQ.Eq (f x) NNQ.one := by
  constructor
  · intro he x hx
    exact NNQ.eq_of_le_of_le (hb x hx)
      ((le_branchMin_iff f hn NNQ.one).mp (NNQ.le_of_eq (NNQ.eq_symm he)) x hx)
  · intro h
    obtain ⟨x,hx,he⟩ := branchMin_attained f hn
    rw [he]
    exact h x hx

theorem probReachesStop_eq_one_iff {src : TermSource S A O D} {e : SegalaEnum S A O D}
    (h : TermCorresponds src e.toTermEnum) (ctl : Moore (Action A D) O M) (k : Nat) (s : S) (m : M) :
    NNQ.Eq (probReachesStop e ctl k s m) NNQ.one ↔ ReachesStop src ctl k s m := by
  have stopCase (n : Nat) (t : S) (q : M) (d : D) (hm : ctl.move q = .stop d) :
      NNQ.Eq (probReachesStop e ctl n t q) NNQ.one ↔ ReachesStop src ctl n t q := by
    rw [prob_stop_at_stop hm, reachesStop_stop_iff hm, ← h.2 t d]
    change NNQ.Eq (if e.terminal t d then NNQ.one else NNQ.zero) NNQ.one ↔ e.terminal t d = true
    cases e.terminal t d <;> simp [NNQ.zero_ne_one, NNQ.eq_refl]
  induction k generalizing s m with
  | zero =>
    cases hm : ctl.move m with
    | stop d => exact stopCase 0 s m d hm
    | cont a =>
      simp only [probReachesStop, probReachesPayoff, hm]
      exact ⟨fun he => False.elim (NNQ.zero_ne_one he), fun hr => False.elim (reachesStop_zero_cont hm hr)⟩
  | succ k ih =>
    cases hm : ctl.move m with
    | stop d => exact stopCase (k+1) s m d hm
    | cont a =>
      rw [reachesStop_succ_cont_iff hm, e.ready_iff h]
      simp only [probReachesStop, probReachesPayoff, hm]
      let f : O × S → NNQ := fun (o,t) => probReachesStop e ctl k t (ctl.update m o)
      change NNQ.Eq (if e.permitted s a then branchMin (fun d => d.expect f) (e.branches s a)
          else NNQ.zero) NNQ.one ↔
        (e.permitted s a = true ∧ e.branches s a ≠ []) ∧
          ∀ o t, src.step s a o t → ReachesStop src ctl k t (ctl.update m o)
      cases hp : e.permitted s a with
      | false => simp [NNQ.zero_ne_one]
      | true =>
        simp only [↓reduceIte, true_and]
        by_cases hn : e.branches s a = []
        · simp [hn, branchMin, NNQ.zero_ne_one]
        · simp [hn]
          have hb (z : O × S) : f z ≤ NNQ.one :=
            probReachesStop_le_one e ctl k z.2 (ctl.update m z.1)
          have branch (d : Dist (O × S)) : NNQ.Eq (d.expect f) NNQ.one ↔
              ∀ z ∈ d.support, NNQ.Eq (f z) NNQ.one :=
            Dist.expect_eq_one_iff (fun z _ => hb z)
          rw [branchMin_eq_one_iff hn (fun d _ => d.expect_le_one (fun z _ => hb z))]
          constructor
          · intro all o t he
            obtain ⟨d,hd,hz⟩ := SegalaEnum.mem_successors.mp ((h.1.1 ..).mpr he)
            exact (ih t (ctl.update m o)).mp ((branch d).mp (all d hd) (o,t) hz)
          · intro all d hd
            apply (branch d).mpr
            rintro ⟨o,t⟩ hz
            exact (ih ..).mpr (all o t ((h.1.1 ..).mp (SegalaEnum.mem_successors.mpr ⟨d,hd,hz⟩)))

theorem probReachesStopFrom_eq_one_iff {src : TermSource S A O D} {e : SegalaEnum S A O D}
    (h : TermCorresponds src e.toTermEnum) (init : Dist S) (ctl : Moore (Action A D) O M)
    (k : Nat) (m : M) : NNQ.Eq (probReachesStopFrom init e ctl k m) NNQ.one ↔
      ∀ s ∈ init.support, ReachesStop src ctl k s m := by
  change NNQ.Eq (init.expect fun s => probReachesStop e ctl k s m) NNQ.one ↔ _
  rw [Dist.expect_eq_one_iff (fun s _ => probReachesStop_le_one e ctl k s m)]
  exact ⟨fun all s hs => (probReachesStop_eq_one_iff h ctl k s m).mp (all s hs),
    fun all s hs => (probReachesStop_eq_one_iff h ctl k s m).mpr (all s hs)⟩

/-- Positive progress requires a positive continuation in *every* offered branch. -/
def PosReachesStop (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M) : Nat → S → M → Prop
  | 0, s, m => match ctl.move m with
    | .stop d => e.terminal s d = true
    | .cont _ => False
  | k+1, s, m => match ctl.move m with
    | .stop d => e.terminal s d = true
    | .cont a => e.permitted s a = true ∧ e.branches s a ≠ [] ∧
        ∀ d ∈ e.branches s a, ∃ z ∈ d.support, PosReachesStop e ctl k z.2 (ctl.update m z.1)

theorem probReachesStop_pos_iff (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M)
    (k : Nat) (s : S) (m : M) : NNQ.zero < probReachesStop e ctl k s m ↔ PosReachesStop e ctl k s m := by
  have stopCase (n : Nat) (t : S) (q : M) (d : D) (hm : ctl.move q = .stop d) :
      NNQ.zero < probReachesStop e ctl n t q ↔ PosReachesStop e ctl n t q := by
    rw [prob_stop_at_stop hm]
    cases n <;> simp only [PosReachesStop, hm] <;> cases e.terminal t d <;> decide
  have hzero : ¬ NNQ.zero < NNQ.zero := by decide
  induction k generalizing s m with
  | zero =>
    cases hm : ctl.move m with
    | stop d => exact stopCase 0 s m d hm
    | cont a => simp only [probReachesStop, probReachesPayoff, PosReachesStop, hm, hzero]
  | succ k ih =>
    cases hm : ctl.move m with
    | stop d => exact stopCase (k+1) s m d hm
    | cont a =>
      simp only [probReachesStop, probReachesPayoff, PosReachesStop, hm]
      cases hp : e.permitted s a with
      | false => simp [hzero]
      | true =>
        simp only [↓reduceIte, true_and]
        by_cases hn : e.branches s a = []
        · simp [hn, branchMin, hzero]
        · simp [hn]
          rw [lt_branchMin_iff _ hn]
          constructor
          · intro all d hd
            obtain ⟨⟨o,t⟩,hz,ht⟩ := (d.expect_pos_iff _).mp (all d hd)
            exact ⟨o,t,hz,(ih ..).mp ht⟩
          · intro all d hd
            obtain ⟨o,t,hz,ht⟩ := all d hd
            exact (d.expect_pos_iff _).mpr ⟨(o,t),hz,(ih ..).mpr ht⟩

end SourceOracle
