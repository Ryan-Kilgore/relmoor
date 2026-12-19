import SourceOracle

namespace SourceOracle
open Core3 (Moore)

/-- `D` is the report alphabet at the handoff boundary, not a set of plant commands. -/
inductive Action (A D : Type*) where
  | cont : A → Action A D
  | stop : D → Action A D
  deriving DecidableEq, Repr

structure TermSource (S A O D : Type*) extends Source S A O where
  terminal : S → D → Prop

structure TermEnum (S A O D : Type*) extends Enumeration S A O where
  terminal : S → D → Bool

def TermCorresponds (src : TermSource S A O D) (e : TermEnum S A O D) : Prop :=
  Corresponds src.toSource e.toEnumeration ∧ ∀ s d, e.terminal s d = true ↔ src.terminal s d

/-- Only commands give path edges. In particular a stop does not create a
synthetic observation or update the controller's memory. -/
inductive TerminalPath (src : TermSource S A O D) (ctl : Moore (Action A D) O M) :
    Nat → S → M → S → M → Prop where
  | here (n : Nat) (s : S) (m : M) : TerminalPath src ctl n s m s m
  | next {n s t z m q a o} : ctl.move m = .cont a → src.step s a o t →
      TerminalPath src ctl n t (ctl.update m o) z q → TerminalPath src ctl (n+1) s m z q

def TerminalSafe (src : TermSource S A O D) (ctl : Moore (Action A D) O M)
    (n : Nat) (s : S) (m : M) : Prop :=
  ∀ t q, TerminalPath src ctl n s m t q →
    match ctl.move q with
    | .stop d => src.terminal t d
    | .cont a => Ready src.toSource t a

def TerminalInvariant (e : TermEnum S A O D) (ctl : Moore (Action A D) O M)
    (cert : List (S × M)) : Prop :=
  ∀ t q, (t,q) ∈ cert → match ctl.move q with
    | .stop d => e.terminal t d = true
    | .cont a => readyTest (e.permitted t a) (e.successors t a) = true ∧
        ∀ o u, (o,u) ∈ e.successors t a → (u,ctl.update q o) ∈ cert

private def terminalTest [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) : Bool :=
  cert.all fun (t,q) => match ctl.move q with
    | .stop d => e.terminal t d
    | .cont a =>
        let row := e.successors t a
        readyTest (e.permitted t a) row && row.all fun (o,u) =>
          decide ((u,ctl.update q o) ∈ cert)

def certifyTerminal [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (s : S) (m : M) : Bool :=
  decide ((s,m) ∈ cert) && terminalTest e ctl cert

def certifyTerminalInitial [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) (initial : List S) (m : M) : Bool :=
  !initial.isEmpty && initial.all (fun s => decide ((s,m) ∈ cert)) && terminalTest e ctl cert

private theorem terminalTest_iff [DecidableEq S] [DecidableEq M] (e : TermEnum S A O D)
    (ctl : Moore (Action A D) O M) (cert : List (S × M)) :
    terminalTest e ctl cert = true ↔ TerminalInvariant e ctl cert := by
  rw [terminalTest, List.all_eq_true]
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

theorem certifyTerminal_iff [DecidableEq S] [DecidableEq M] {e : TermEnum S A O D}
    {ctl : Moore (Action A D) O M} {cert : List (S × M)} {s m} :
    certifyTerminal e ctl cert s m = true ↔ (s,m) ∈ cert ∧ TerminalInvariant e ctl cert := by
  simp only [certifyTerminal, Bool.and_eq_true, decide_eq_true_eq, terminalTest_iff]

theorem certifyTerminalInitial_iff [DecidableEq S] [DecidableEq M] {e : TermEnum S A O D}
    {ctl : Moore (Action A D) O M} {cert : List (S × M)} {initial m} :
    certifyTerminalInitial e ctl cert initial m = true ↔
      initial ≠ [] ∧ (∀ s ∈ initial, (s,m) ∈ cert) ∧ TerminalInvariant e ctl cert := by
  simp only [certifyTerminalInitial, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, terminalTest_iff, and_assoc]

theorem terminalInvariant_safe [DecidableEq S] [DecidableEq M] {src : TermSource S A O D}
    {e : TermEnum S A O D} (rows : TermCorresponds src e) {ctl : Moore (Action A D) O M}
    {cert : List (S × M)} (inv : TerminalInvariant e ctl cert) {s m} (start : (s,m) ∈ cert) :
    ∀ n, TerminalSafe src ctl n s m := by
  have follow {n x y t q} (path : TerminalPath src ctl n x y t q) (hx : (x,y) ∈ cert) :
      (t,q) ∈ cert := by
    induction path with
    | here => exact hx
    | next hm edge _ ih =>
      have h := inv _ _ hx
      rw [hm] at h
      exact ih (h.2 _ _ ((rows.1.1 ..).mpr edge))
  intro n t q path
  have h := inv t q (follow path start)
  cases hm : ctl.move q with
  | stop d =>
    rw [hm] at h
    exact (rows.2 t d).mp h
  | cont a =>
    rw [hm] at h
    exact (readyTest_iff rows.1 t a).mp h.1

theorem certifyTerminalInitial_sound [DecidableEq S] [DecidableEq M] {src : TermSource S A O D}
    {e : TermEnum S A O D} (rows : TermCorresponds src e) {ctl : Moore (Action A D) O M}
    {cert : List (S × M)} {initial m} (pass : certifyTerminalInitial e ctl cert initial m = true) :
    ∀ s ∈ initial, ∀ n, TerminalSafe src ctl n s m := by
  obtain ⟨_, start, inv⟩ := certifyTerminalInitial_iff.mp pass
  exact fun s hs => terminalInvariant_safe rows inv (start s hs)

end SourceOracle
