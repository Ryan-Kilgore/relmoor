import SourceOracle

namespace SourceOracle
open Core3 (Moore)

private def certificateTest [DecidableEq S] [DecidableEq M] (e : Enumeration S A O)
    (ctl : Moore A O M) (cert : List (S × M)) : Bool :=
  cert.all fun (t,q) =>
    let a := ctl.move q
    let row := e.successors t a
    readyTest (e.permitted t a) row && row.all fun (o,t') =>
      decide ((t',ctl.update q o) ∈ cert)

/-- An unbounded safety oracle for a *supplied finite inductive invariant*.
The state and controller memory stay paired; neither type need be finite.
A false answer rejects this certificate, not necessarily the controller. -/
def certify [DecidableEq S] [DecidableEq M] (e : Enumeration S A O)
    (ctl : Moore A O M) (cert : List (S × M)) (s : S) (m : M) : Bool :=
  decide ((s,m) ∈ cert) && certificateTest e ctl cert

/-- Check every initial state at one common memory. Initial coverage is a
separate premise, as in `checkInitial`. -/
def certifyInitial [DecidableEq S] [DecidableEq M] (e : Enumeration S A O)
    (ctl : Moore A O M) (cert : List (S × M)) (initial : List S) (m : M) : Bool :=
  initial.isEmpty ||
    (initial.all (fun s => decide ((s,m) ∈ cert)) && certificateTest e ctl cert)

/-- The semantic contents of a certificate relative to its enumerable rows. -/
def CertificateInvariant (e : Enumeration S A O) (ctl : Moore A O M)
    (cert : List (S × M)) : Prop :=
  ∀ s m, (s,m) ∈ cert →
    readyTest (e.permitted s (ctl.move m)) (e.successors s (ctl.move m)) = true ∧
    ∀ o t, (o,t) ∈ e.successors s (ctl.move m) → (t,ctl.update m o) ∈ cert

private theorem certificateTest_iff [DecidableEq S] [DecidableEq M] (e : Enumeration S A O)
    (ctl : Moore A O M) (cert : List (S × M)) :
    certificateTest e ctl cert = true ↔ CertificateInvariant e ctl cert := by
  simp only [certificateTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun h x q hx => ⟨(h (x,q) hx).1, fun o t => (h (x,q) hx).2 (o,t)⟩,
    fun h ⟨x,q⟩ hx => ⟨(h x q hx).1, fun ⟨o,t⟩ => (h x q hx).2 o t⟩⟩

theorem certify_iff [DecidableEq S] [DecidableEq M] (e : Enumeration S A O)
    (ctl : Moore A O M) (cert : List (S × M)) (s : S) (m : M) :
    certify e ctl cert s m = true ↔ (s,m) ∈ cert ∧ CertificateInvariant e ctl cert := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, certificateTest_iff]

theorem certifyInitial_each [DecidableEq S] [DecidableEq M]
    {e : Enumeration S A O} {ctl : Moore A O M} {cert : List (S × M)} {initial m}
    (passed : certifyInitial e ctl cert initial m = true) {s} (hs : s ∈ initial) :
    certify e ctl cert s m = true := by
  have live : initial.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hs)
  simp only [certifyInitial, live, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, certificateTest_iff] at passed
  exact (certify_iff ..).mpr ⟨passed.1 s hs, passed.2⟩

theorem certifyInitial_of_invariant [DecidableEq S] [DecidableEq M]
    {e : Enumeration S A O} {ctl : Moore A O M} {cert : List (S × M)} {initial m}
    (h : CertificateInvariant e ctl cert) (start : ∀ s ∈ initial, (s,m) ∈ cert) :
    certifyInitial e ctl cert initial m = true := by
  simp only [certifyInitial, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, certificateTest_iff]
  exact Or.inr ⟨start, h⟩

theorem certify_sound [DecidableEq S] [DecidableEq M] {src : Source S A O}
    {e : Enumeration S A O} (h : Corresponds src e) (ctl : Moore A O M)
    (cert : List (S × M)) {s m} (pass : certify e ctl cert s m = true) :
    ∀ n, Safe src ctl n s m := by
  obtain ⟨start, invariant⟩ := (certify_iff e ctl cert s m).mp pass
  have inv {n x y t q} (path : Path src ctl n x y t q) (hx : (x,y) ∈ cert) :
      (t,q) ∈ cert := by
    induction path with
    | here => exact hx
    | next edge _ ih =>
      apply ih
      exact (invariant _ _ hx).2 _ _ ((h.1 ..).2 edge)
  intro n t q path
  exact (readyTest_iff h t (ctl.move q)).1 ((invariant t q (inv path start)).1)

theorem certifyInitial_sound [DecidableEq S] [DecidableEq M] {src : Source S A O}
    {e : Enumeration S A O} (h : Corresponds src e) (ctl : Moore A O M)
    (cert : List (S × M)) {initial m} (pass : certifyInitial e ctl cert initial m = true) :
    ∀ s ∈ initial, ∀ n, Safe src ctl n s m :=
  fun _ hs => certify_sound h ctl cert (certifyInitial_each pass hs)

-- The closed loop at 1 has a finite invariant. The alleged invariant at 0
-- omits the second successor: readiness at the starting state is not enough.
#eval certify Examples.branching Examples.controller [(1,())] 1 ()
#eval certify Examples.branching Examples.controller [(0,()),(1,())] 0 ()

theorem example_loop_safe : ∀ n, Safe Examples.relational Examples.controller n 1 () :=
  certify_sound Examples.branching_corresponds _ [(1,())] (by decide)

end SourceOracle
