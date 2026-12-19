import Terminal

namespace SourceOracle
open Core3 (Moore)

/-- At most `k` physical steps before a truthful stop on every branch. -/
inductive ReachesStop (src : TermSource S A O D) (ctl : Moore (Action A D) O M) :
    Nat → S → M → Prop where
  | stop {k s m d} : ctl.move m = .stop d → src.terminal s d → ReachesStop src ctl k s m
  | cont {k s m a} : ctl.move m = .cont a → Ready src.toSource s a →
      (∀ o t, src.step s a o t → ReachesStop src ctl k t (ctl.update m o)) →
      ReachesStop src ctl (k+1) s m

theorem reachesStop_terminalSafe {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {k s m} (h : ReachesStop src ctl k s m) : ∀ n, TerminalSafe src ctl n s m := by
  induction h with
  | stop hm truth =>
    intro n t q path
    cases path with
    | here => simpa only [hm] using truth
    | next move => rw [hm] at move; cases move
  | cont hm ready _ ih =>
    intro n t q path
    cases path with
    | here => simpa only [hm] using ready
    | next move edge tail =>
      rw [hm, Action.cont.injEq] at move
      subst move
      exact ih _ _ edge _ _ _ tail

theorem ReachesStop.weaken {src : TermSource S A O D} {ctl : Moore (Action A D) O M}
    {k l s m} (h : ReachesStop src ctl k s m) (le : k ≤ l) : ReachesStop src ctl l s m := by
  induction h generalizing l with
  | stop hm truth => exact .stop hm truth
  | cont hm ready _ ih =>
    cases l with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ l => exact .cont hm ready (fun o t edge => ih o t edge (Nat.le_of_succ_le_succ le))

def RankInvariant (e : TermEnum S A O D) (ctl : Moore (Action A D) O M)
    (cert : List (S × M)) (rank : M → Nat) : Prop :=
  ∀ t q, (t,q) ∈ cert → match ctl.move q with
    | .stop d => e.terminal t d = true
    | .cont a => readyTest (e.permitted t a) (e.successors t a) = true ∧
        ∀ o u, (o,u) ∈ e.successors t a →
          (u,ctl.update q o) ∈ cert ∧ rank (ctl.update q o) < rank q

private def rankTest [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : M → Nat) : Bool :=
  cert.all fun (t,q) => match ctl.move q with
    | .stop d => e.terminal t d
    | .cont a =>
        let row := e.successors t a
        readyTest (e.permitted t a) row && row.all fun (o,u) =>
          let q' := ctl.update q o
          decide ((u,q') ∈ cert) && decide (rank q' < rank q)

def certifyRank [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : M → Nat) (s : S) (m : M) : Bool :=
  decide ((s,m) ∈ cert) && rankTest e ctl cert rank

def certifyRankInitial [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : M → Nat)
    (initial : List S) (m : M) : Bool :=
  !initial.isEmpty && initial.all (fun s => decide ((s,m) ∈ cert)) && rankTest e ctl cert rank

private theorem rankTest_iff [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (rank : M → Nat) :
    rankTest e ctl cert rank = true ↔ RankInvariant e ctl cert rank := by
  rw [rankTest, List.all_eq_true]
  constructor
  · intro h t q hp
    have ht := h (t,q) hp
    cases hm : ctl.move q with
    | stop d => simpa [hm] using ht
    | cont a =>
      simp only [hm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht ⊢
      exact ⟨ht.1, fun o u => ht.2 (o,u)⟩
  · rintro h ⟨t,q⟩ hp
    have ht := h t q hp
    cases hm : ctl.move q with
    | stop d => simpa [hm] using ht
    | cont a =>
      simp only [hm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht ⊢
      exact ⟨ht.1, fun ⟨o,u⟩ => ht.2 o u⟩

theorem certifyRank_iff [DecidableEq S] [DecidableEq M] {e : TermEnum S A O D}
    {ctl : Moore (Action A D) O M} {cert : List (S × M)} {rank s m} :
    certifyRank e ctl cert rank s m = true ↔ (s,m) ∈ cert ∧ RankInvariant e ctl cert rank := by
  simp only [certifyRank, Bool.and_eq_true, decide_eq_true_eq, rankTest_iff]

theorem certifyRankInitial_iff [DecidableEq S] [DecidableEq M] {e : TermEnum S A O D}
    {ctl : Moore (Action A D) O M} {cert : List (S × M)} {rank initial m} :
    certifyRankInitial e ctl cert rank initial m = true ↔
      initial ≠ [] ∧ (∀ s ∈ initial, (s,m) ∈ cert) ∧ RankInvariant e ctl cert rank := by
  simp only [certifyRankInitial, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, rankTest_iff, and_assoc]

private theorem rankInvariant_progress {src : TermSource S A O D} {e : TermEnum S A O D}
    (rows : TermCorresponds src e) {ctl : Moore (Action A D) O M} {cert rank}
    (inv : RankInvariant e ctl cert rank) {s m} (start : (s,m) ∈ cert) :
    ReachesStop src ctl (rank m) s m := by
  suffices ∀ k s m, rank m = k → (s,m) ∈ cert → ReachesStop src ctl k s m from
    this _ _ _ rfl start
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s m eq hp
    have h := inv s m hp
    cases hm : ctl.move m with
    | stop d => exact .stop hm ((rows.2 s d).mp (by simpa only [hm] using h))
    | cont a =>
      rw [hm] at h
      have ready := (readyTest_iff rows.1 s a).mp h.1
      cases k with
      | zero =>
        obtain ⟨o,t,edge⟩ := ready.2
        exact False.elim (Nat.not_lt_zero _ (eq ▸ (h.2 o t ((rows.1.1 ..).mpr edge)).2))
      | succ k =>
        refine .cont hm ready (fun o t edge => ?_)
        obtain ⟨target,drop⟩ := h.2 o t ((rows.1.1 ..).mpr edge)
        have lt : rank (ctl.update m o) < k+1 := eq ▸ drop
        exact (ih _ lt _ _ rfl target).weaken (Nat.le_of_lt_succ lt)

theorem certifyRank_sound [DecidableEq S] [DecidableEq M] {src : TermSource S A O D}
    {e : TermEnum S A O D} (rows : TermCorresponds src e) {ctl : Moore (Action A D) O M}
    {cert rank s m} (pass : certifyRank e ctl cert rank s m = true) :
    ReachesStop src ctl (rank m) s m :=
  rankInvariant_progress rows (certifyRank_iff.mp pass).2 (certifyRank_iff.mp pass).1

theorem certifyRankInitial_sound [DecidableEq S] [DecidableEq M] {src : TermSource S A O D}
    {e : TermEnum S A O D} (rows : TermCorresponds src e) {ctl : Moore (Action A D) O M}
    {cert rank initial m} (pass : certifyRankInitial e ctl cert rank initial m = true) :
    ∀ s ∈ initial, ReachesStop src ctl (rank m) s m := by
  obtain ⟨_, start, inv⟩ := certifyRankInitial_iff.mp pass
  exact fun s hs => rankInvariant_progress rows inv (start s hs)

end SourceOracle
