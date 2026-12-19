import Progress

namespace SourceOracle
open Core3 (Moore)

/-- A finite path counting exactly the supplied edges. `avoid` must hold
at every visit, including both endpoints. Other edges are not counted;
no fairness or eventual supply is assumed. -/
inductive SupplyPath (src : TermSource S A O D) (ctl : Moore (Action A D) O M)
    (supply : S → A → O → S → Prop) (avoid : S → Prop) :
    Nat → S → M → S → M → Prop where
  | here {s m} : avoid s → SupplyPath src ctl supply avoid 0 s m s m
  | supplied {k s t z m q a o} : avoid s → ctl.move m = .cont a →
      src.step s a o t → supply s a o t →
      SupplyPath src ctl supply avoid k t (ctl.update m o) z q →
      SupplyPath src ctl supply avoid (k+1) s m z q
  | unsupplied {k s t z m q a o} : avoid s → ctl.move m = .cont a →
      src.step s a o t → ¬ supply s a o t →
      SupplyPath src ctl supply avoid k t (ctl.update m o) z q →
      SupplyPath src ctl supply avoid k s m z q

/-- A certified undischarged configuration is ready, cannot stop, and has
positive rank. Every actual enumerated successor remains certified; supply
strictly decreases rank, while other steps may preserve it. -/
def ObligationInvariant (e : TermEnum S A O D) (ctl : Moore (Action A D) O M)
    (cert : List (S × M)) (rank : S × M → Nat) (dischargedB : S → Bool)
    (supplyB : S → A → O → S → Bool) : Prop :=
  ∀ s m, (s,m) ∈ cert → dischargedB s = false →
    0 < rank (s,m) ∧ match ctl.move m with
    | .stop _ => False
    | .cont a => readyTest (e.permitted s a) (e.successors s a) = true ∧
        ∀ o t, (o,t) ∈ e.successors s a →
          (t,ctl.update m o) ∈ cert ∧
          (if supplyB s a o t then rank (t,ctl.update m o) < rank (s,m)
           else rank (t,ctl.update m o) ≤ rank (s,m))

private def obligationTest [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : S × M → Nat)
    (dischargedB : S → Bool) (supplyB : S → A → O → S → Bool) : Bool :=
  cert.all fun (s,m) => dischargedB s ||
    (decide (0 < rank (s,m)) && match ctl.move m with
    | .stop _ => false
    | .cont a => readyTest (e.permitted s a) (e.successors s a) &&
        (e.successors s a).all fun (o,t) =>
          decide ((t,ctl.update m o) ∈ cert) &&
            if supplyB s a o t then decide (rank (t,ctl.update m o) < rank (s,m))
            else decide (rank (t,ctl.update m o) ≤ rank (s,m)))

def certifyObligation [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : S × M → Nat)
    (dischargedB : S → Bool) (supplyB : S → A → O → S → Bool) (s : S) (m : M) : Bool :=
  decide ((s,m) ∈ cert) && obligationTest e ctl cert rank dischargedB supplyB

def certifyObligationInitial [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : S × M → Nat)
    (dischargedB : S → Bool) (supplyB : S → A → O → S → Bool)
    (initial : List S) (m : M) : Bool :=
  !initial.isEmpty && initial.all (fun s => decide ((s,m) ∈ cert)) &&
    obligationTest e ctl cert rank dischargedB supplyB

private theorem obligationTest_iff [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : S × M → Nat)
    (dischargedB : S → Bool) (supplyB : S → A → O → S → Bool) :
    obligationTest e ctl cert rank dischargedB supplyB = true ↔
      ObligationInvariant e ctl cert rank dischargedB supplyB := by
  rw [obligationTest, List.all_eq_true]
  constructor
  · intro h s m hp hd
    have ht := h (s,m) hp
    simp only [hd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨ht.1, ?_⟩
    cases hm : ctl.move m with
    | stop d => simpa [hm] using ht.2
    | cont a =>
      simp only [hm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht ⊢
      refine ⟨ht.2.1, fun o t mem => ?_⟩
      have hh := ht.2.2 (o,t) mem
      cases hs : supplyB s a o t <;> simpa [hs] using hh
  · rintro h ⟨s,m⟩ hp
    cases hd : dischargedB s with
    | true => simp [hd]
    | false =>
      have ht := h s m hp hd
      simp only [hd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨ht.1, ?_⟩
      cases hm : ctl.move m with
      | stop d => simpa [hm] using ht.2
      | cont a =>
        simp only [hm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht ⊢
        refine ⟨ht.2.1, fun ⟨o,t⟩ mem => ?_⟩
        have hh := ht.2.2 o t mem
        cases hs : supplyB s a o t <;> simpa [hs] using hh

theorem certifyObligation_iff [DecidableEq S] [DecidableEq M] {e : TermEnum S A O D}
    {ctl : Moore (Action A D) O M} {cert rank dischargedB supplyB s m} :
    certifyObligation e ctl cert rank dischargedB supplyB s m = true ↔
      (s,m) ∈ cert ∧ ObligationInvariant e ctl cert rank dischargedB supplyB := by
  simp only [certifyObligation, Bool.and_eq_true, decide_eq_true_eq, obligationTest_iff]

theorem certifyObligationInitial_iff [DecidableEq S] [DecidableEq M] {e : TermEnum S A O D}
    {ctl : Moore (Action A D) O M} {cert rank dischargedB supplyB initial m} :
    certifyObligationInitial e ctl cert rank dischargedB supplyB initial m = true ↔
      initial ≠ [] ∧ (∀ s ∈ initial, (s,m) ∈ cert) ∧
        ObligationInvariant e ctl cert rank dischargedB supplyB := by
  simp only [certifyObligationInitial, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, obligationTest_iff, and_assoc]

theorem obligationInvariant_no_undischarged_path {src : TermSource S A O D}
    {e : TermEnum S A O D} (rows : TermCorresponds src e) {ctl : Moore (Action A D) O M}
    {cert rank dischargedB supplyB} {discharged : S → Prop} {supply : S → A → O → S → Prop}
    (discharge_exact : ∀ s, dischargedB s = true ↔ discharged s)
    (supply_exact : ∀ s a o t, supplyB s a o t = true ↔ supply s a o t)
    (inv : ObligationInvariant e ctl cert rank dischargedB supplyB) {k s m z q}
    (start : (s,m) ∈ cert) (bound : rank (s,m) ≤ k) :
    ¬ SupplyPath src ctl supply (fun s => ¬ discharged s) k s m z q := by
  intro path
  revert start bound
  induction path with
  | here avoid =>
    intro start bound
    have hd : dischargedB _ = false := Bool.eq_false_iff.mpr (fun h => avoid ((discharge_exact _).mp h))
    exact Nat.not_lt_of_ge bound (inv _ _ start hd).1
  | supplied avoid hm edge supplied tail ih =>
    intro start bound
    have hd : dischargedB _ = false := Bool.eq_false_iff.mpr (fun h => avoid ((discharge_exact _).mp h))
    have h := (inv _ _ start hd).2
    rw [hm] at h
    obtain ⟨target, drop⟩ := h.2 _ _ ((rows.1.1 ..).mpr edge)
    rw [(supply_exact ..).mpr supplied] at drop
    exact ih target (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le drop bound))
  | unsupplied avoid hm edge notSupplied tail ih =>
    intro start bound
    have hd : dischargedB _ = false := Bool.eq_false_iff.mpr (fun h => avoid ((discharge_exact _).mp h))
    have h := (inv _ _ start hd).2
    rw [hm] at h
    obtain ⟨target, drop⟩ := h.2 _ _ ((rows.1.1 ..).mpr edge)
    have hs : supplyB _ _ _ _ = false := Bool.eq_false_iff.mpr (fun h => notSupplied ((supply_exact ..).mp h))
    rw [hs] at drop
    exact ih target (Nat.le_trans drop bound)

/-- Split a stop-ending path at a discharge cut on that branch; the
endpoint itself may be the cut. Discharge need not persist to the stop. -/
theorem obligationInvariant_no_premature_stop {src : TermSource S A O D}
    {e : TermEnum S A O D} (rows : TermCorresponds src e) {ctl : Moore (Action A D) O M}
    {cert rank dischargedB supplyB} {discharged : S → Prop}
    (discharge_exact : ∀ s, dischargedB s = true ↔ discharged s)
    (inv : ObligationInvariant e ctl cert rank dischargedB supplyB) {n s m t q d}
    (start : (s,m) ∈ cert) (path : TerminalPath src ctl n s m t q)
    (stop : ctl.move q = .stop d) :
    ∃ l r u p, l+r=n ∧ TerminalPath src ctl l s m u p ∧ discharged u ∧
      TerminalPath src ctl r u p t q := by
  revert start stop
  induction path with
  | here n s m =>
    intro start stop
    cases hd : dischargedB s with
    | true => exact ⟨0, n, s, m, Nat.zero_add n, .here 0 s m, (discharge_exact s).mp hd, .here n s m⟩
    | false =>
      have h := (inv s m start hd).2
      rw [stop] at h
      exact False.elim h
  | @next n s x t m q a o hm edge tail ih =>
    intro start stop
    cases hd : dischargedB s with
    | true => exact ⟨0, n+1, s, m, Nat.zero_add _, .here 0 s m, (discharge_exact s).mp hd, .next hm edge tail⟩
    | false =>
      have h := (inv s m start hd).2
      rw [hm] at h
      have target := (h.2 o x ((rows.1.1 ..).mpr edge)).1
      obtain ⟨l,r,u,p,eq,pre,done,post⟩ := ih target stop
      refine ⟨l+1,r,u,p, ?_, .next hm edge pre, done, post⟩
      change Nat.succ l + r = Nat.succ n
      rw [Nat.succ_add, eq]

theorem certifyObligationInitial_sound [DecidableEq S] [DecidableEq M]
    {src : TermSource S A O D} {e : TermEnum S A O D} (rows : TermCorresponds src e)
    {ctl : Moore (Action A D) O M} {cert rank dischargedB supplyB initial m}
    {discharged : S → Prop} {supply : S → A → O → S → Prop}
    (discharge_exact : ∀ s, dischargedB s = true ↔ discharged s)
    (supply_exact : ∀ s a o t, supplyB s a o t = true ↔ supply s a o t)
    (pass : certifyObligationInitial e ctl cert rank dischargedB supplyB initial m = true) :
    ∀ s ∈ initial,
      (∀ k z q, rank (s,m) ≤ k → ¬ SupplyPath src ctl supply (fun s => ¬ discharged s) k s m z q) ∧
      (∀ n t q d, TerminalPath src ctl n s m t q → ctl.move q = .stop d →
        ∃ l r u p, l+r=n ∧ TerminalPath src ctl l s m u p ∧ discharged u ∧
          TerminalPath src ctl r u p t q) := by
  obtain ⟨_, start, inv⟩ := certifyObligationInitial_iff.mp pass
  intro s hs
  exact ⟨fun k z q bound => obligationInvariant_no_undischarged_path rows discharge_exact supply_exact inv (start s hs) bound,
    fun n t q d path stop => obligationInvariant_no_premature_stop rows discharge_exact inv (start s hs) path stop⟩

/-- An available service edge does not prevent an honest unknown report from
stopping immediately, before service has happened. -/
private def prematureSource : TermSource Bool Unit Unit Unit where
  step s _ _ t := s = false ∧ t = true
  permitted _ _ := True
  terminal _ _ := True

private def prematureEnum : TermEnum Bool Unit Unit Unit where
  successors s _ := if s then [] else [((), true)]
  permitted _ _ := true
  terminal _ _ := true

private def prematureController : Moore (Action Unit Unit) Unit Unit where
  move _ := .stop ()
  update _ _ := ()

theorem reachesStop_not_obligation :
    TermCorresponds prematureSource prematureEnum ∧
    prematureSource.step false () () true ∧
    ReachesStop prematureSource prematureController 0 false () ∧
    false ≠ true ∧
    (∀ (cert : List (Bool × Unit)) (rank : Bool × Unit → Nat) (supplyB : Bool → Unit → Unit → Bool → Bool),
      (false, ()) ∈ cert →
      ¬ ObligationInvariant prematureEnum prematureController cert rank (fun s => s) supplyB) := by
  refine ⟨?_, ⟨rfl, rfl⟩, .stop rfl trivial, Bool.false_ne_true, ?_⟩
  · constructor
    · constructor
      · intro s a o t
        cases s <;> cases t <;> cases a <;> cases o <;>
          simp [prematureSource, prematureEnum]
      · intro s a
        simp [prematureSource, prematureEnum]
    · intro s d
      simp [prematureSource, prematureEnum]
  · intro cert rank supplyB start inv
    exact (inv false () start rfl).2

end SourceOracle
