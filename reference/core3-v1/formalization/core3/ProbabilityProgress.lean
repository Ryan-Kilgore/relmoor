import Progress
import Segala

namespace SourceOracle
open Core3 (Dist Moore NNQ)

/-- Minimum of a nonempty menu; the empty menu has value zero (deadlock). -/
def branchMin (f : X → NNQ) : List X → NNQ
  | [] => NNQ.zero
  | x::xs => match xs with
    | [] => f x
    | _::_ => (f x).min (branchMin f xs)

theorem branchMin_attained (f : X → NNQ) {xs : List X} (h : xs ≠ []) :
    ∃ x ∈ xs, branchMin f xs = f x := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x,List.mem_cons_self,rfl⟩
    | cons y ys =>
      simp only [branchMin, NNQ.min]
      change ∃ z ∈ x::y::ys, (if f x ≤ branchMin f (y::ys) then f x else branchMin f (y::ys)) = f z
      split
      · exact ⟨x,List.mem_cons_self,rfl⟩
      · obtain ⟨z,hz,he⟩ := ih (List.cons_ne_nil _ _)
        exact ⟨z,List.mem_cons_of_mem _ hz,he⟩

theorem branchMin_le (f : X → NNQ) {xs : List X} {x : X} (hx : x ∈ xs) : branchMin f xs ≤ f x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases ys with
    | nil =>
      have he : x = y := List.mem_singleton.mp hx
      subst x
      exact NNQ.le_refl _
    | cons z zs =>
      change (f y).min (branchMin f (z::zs)) ≤ f x
      rcases List.mem_cons.mp hx with rfl | ht
      · exact NNQ.min_le_left ..
      · exact NNQ.le_trans (NNQ.min_le_right ..) (ih ht)

theorem le_branchMin_iff (f : X → NNQ) {xs : List X} (hn : xs ≠ []) (q : NNQ) :
    q ≤ branchMin f xs ↔ ∀ x ∈ xs, q ≤ f x := by
  refine ⟨fun h _ hx => NNQ.le_trans h (branchMin_le f hx),?_⟩
  intro h
  obtain ⟨x,hx,he⟩ := branchMin_attained f hn
  exact he ▸ h x hx

theorem lt_branchMin_iff (f : X → NNQ) {xs : List X} (hn : xs ≠ []) (q : NNQ) :
    q < branchMin f xs ↔ ∀ x ∈ xs, q < f x := by
  refine ⟨fun h _ hx => NNQ.lt_of_lt_of_le h (branchMin_le f hx),?_⟩
  intro h
  obtain ⟨x,hx,he⟩ := branchMin_attained f hn
  exact he ▸ h x hx

theorem branchMin_mono {f g : X → NNQ} {xs : List X} (h : ∀ x ∈ xs, f x ≤ g x) :
    branchMin f xs ≤ branchMin g xs := by
  cases xs with
  | nil => exact NNQ.le_refl _
  | cons x xs =>
    apply (le_branchMin_iff g (List.cons_ne_nil x xs) _).mpr
    exact fun y hy => NNQ.le_trans (branchMin_le f hy) (h y hy)

def stopValue (payoff : D → NNQ) (e : SegalaEnum S A O D) (s : S) (d : D) : NNQ :=
  if e.terminal s d then payoff d else NNQ.zero

/-- Worst-case bounded payoff under a full-history, full-state scheduler.
The scheduler chooses a branch before sampling the paired observation and target. -/
def probReachesPayoff (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) : Nat → S → M → NNQ
  | 0, s, m => match ctl.move m with
    | .stop d => stopValue payoff e s d
    | .cont _ => NNQ.zero
  | k+1, s, m => match ctl.move m with
    | .stop d => stopValue payoff e s d
    | .cont a => if e.permitted s a then branchMin (fun d =>
        d.expect fun (o,t) => probReachesPayoff payoff e ctl k t (ctl.update m o)) (e.branches s a)
      else NNQ.zero

def probReachesStop (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M) :=
  probReachesPayoff (fun _ => NNQ.one) e ctl

def reportPayoff [BEq D] (d₀ d : D) : NNQ := if d == d₀ then NNQ.one else NNQ.zero

def probReachesStopWith [BEq D] (d₀ : D) (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M) :=
  probReachesPayoff (reportPayoff d₀) e ctl

/-- The full-state scheduler also sees the realized initial state. -/
def probReachesPayoffFrom (init : Dist S) (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (k : Nat) (m : M) : NNQ :=
  init.expect fun s => probReachesPayoff payoff e ctl k s m

def probReachesStopFrom (init : Dist S) (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M) :=
  probReachesPayoffFrom init (fun _ => NNQ.one) e ctl

def probReachesStopWithFrom [BEq D] (d₀ : D) (init : Dist S) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) := probReachesPayoffFrom init (reportPayoff d₀) e ctl

private theorem branchMin_le_one {f : X → NNQ} {xs : List X} (h : ∀ x ∈ xs, f x ≤ NNQ.one) :
    branchMin f xs ≤ NNQ.one := by
  cases xs with
  | nil => exact NNQ.zero_le _
  | cons x xs => exact NNQ.le_trans (branchMin_le f List.mem_cons_self) (h x List.mem_cons_self)

theorem probReachesPayoff_le_one (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (h : ∀ d, payoff d ≤ NNQ.one) (k : Nat) (s : S) (m : M) :
    probReachesPayoff payoff e ctl k s m ≤ NNQ.one := by
  have stopBound (s : S) (d : D) : stopValue payoff e s d ≤ NNQ.one := by
    unfold stopValue
    split
    · exact h _
    · exact NNQ.zero_le _
  induction k generalizing s m with
  | zero =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · exact NNQ.zero_le _
    · exact stopBound ..
  | succ k ih =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · split
      · exact branchMin_le_one (fun d _ => Dist.expect_le_one (fun (_,_) _ => ih ..))
      · exact NNQ.zero_le _
    · exact stopBound ..

theorem probReachesStop_le_one (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M)
    (k : Nat) (s : S) (m : M) : probReachesStop e ctl k s m ≤ NNQ.one :=
  probReachesPayoff_le_one _ _ _ (fun _ => NNQ.le_refl _) _ _ _

theorem probReachesPayoff_mono (payoff : D → NNQ) (e : SegalaEnum S A O D)
    (ctl : Moore (Action A D) O M) (k : Nat) (s : S) (m : M) :
    probReachesPayoff payoff e ctl k s m ≤ probReachesPayoff payoff e ctl (k+1) s m := by
  induction k generalizing s m with
  | zero =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · exact NNQ.zero_le _
    · exact NNQ.le_refl _
  | succ k ih =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, hm]
    · rename_i a
      cases e.permitted s a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact NNQ.le_refl _
      · exact branchMin_mono (fun _ _ => Dist.expect_le (fun (_,_) _ => ih ..))
    · exact NNQ.le_refl _

theorem probReachesStop_mono (e : SegalaEnum S A O D) (ctl : Moore (Action A D) O M)
    {k l : Nat} (h : k ≤ l) (s : S) (m : M) : probReachesStop e ctl k s m ≤ probReachesStop e ctl l s m := by
  induction h with
  | refl => exact NNQ.le_refl _
  | step _ ih => exact NNQ.le_trans ih (probReachesPayoff_mono _ _ _ _ _ _)

end SourceOracle
