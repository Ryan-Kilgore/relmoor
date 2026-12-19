import AntichainSynthesize
import SynthesisNumbered

namespace SourceOracle.Synthesis
open Core3 (Moore)

variable {S A O M : Type*} [DecidableEq S] [DecidableEq M]

private def nodes (cert : List (S × M)) : List (Option (S × M)) :=
  none :: cert.map some

private def adjacent (e : Enumeration S A O) (ctl : Moore A O M) (initial : List S) (m0 : M) :
    Option (S × M) → List (Option (S × M))
  | none => initial.map fun s => some (s,m0)
  | some (s,m) => (e.successors s (ctl.move m)).map fun (o,t) => some (t,ctl.update m o)

/-- The virtual root seeds all initial pairs. The certificate stores only the
reachable pairs, even if its supplied inductive envelope is an overapproximation. -/
def reachableCert (e : Enumeration S A O) (ctl : Moore A O M) (cert : List (S × M))
    (initial : List S) (m0 : M) : List (S × M) :=
  (reachable (nodes cert) (adjacent e ctl initial m0) none).filterMap id

private theorem mem_reachableCert {e : Enumeration S A O} {ctl : Moore A O M}
    {cert : List (S × M)} {initial : List S} {m0 : M} {p : S × M} :
    p ∈ reachableCert e ctl cert initial m0 ↔
      Reaches (nodes cert) (adjacent e ctl initial m0) none (some p) := by
  simp only [reachableCert, List.mem_filterMap, id_eq, mem_reachable]
  exact ⟨fun ⟨_,h,rfl⟩ => h, fun h => ⟨some p,h,rfl⟩⟩

omit [DecidableEq S] [DecidableEq M] in
private theorem mem_nodes {p : S × M} {cert : List (S × M)} : some p ∈ nodes cert ↔ p ∈ cert := by
  simp [nodes]

private theorem reachableCert_subset {e : Enumeration S A O} {ctl : Moore A O M}
    {cert : List (S × M)} {initial : List S} {m0 : M} : reachableCert e ctl cert initial m0 ⊆ cert := by
  intro p h
  obtain ⟨q, hq, rfl⟩ := List.mem_filterMap.mp h
  unfold reachable at hq
  exact mem_nodes.mp (List.mem_of_mem_filter hq)

private theorem seed_reaches {e : Enumeration S A O} {ctl : Moore A O M}
    {cert : List (S × M)} {initial : List S} {m0 : M} {s : S}
    (hs : s ∈ initial) (h : (s,m0) ∈ cert) : (s,m0) ∈ reachableCert e ctl cert initial m0 :=
  mem_reachableCert.mpr (.step (.start List.mem_cons_self) (mem_nodes.mpr h)
    (List.mem_map.mpr ⟨s,hs,rfl⟩))

private theorem step_reaches {e : Enumeration S A O} {ctl : Moore A O M}
    {cert : List (S × M)} {initial : List S} {m0 m : M} {s t : S} {o : O}
    (inv : CertificateInvariant e ctl cert) (h : (s,m) ∈ reachableCert e ctl cert initial m0)
    (edge : (o,t) ∈ e.successors s (ctl.move m)) :
    (t,ctl.update m o) ∈ reachableCert e ctl cert initial m0 :=
  mem_reachableCert.mpr (.step (mem_reachableCert.mp h)
    (mem_nodes.mpr ((inv s m (reachableCert_subset h)).2 o t edge))
    (List.mem_map.mpr ⟨(o,t),edge,rfl⟩))

omit [DecidableEq S] [DecidableEq M] in
private theorem path_snoc {src : Source S A O} {ctl : Moore A O M} {n : Nat} {s t u : S}
    {m q : M} {o : O} (p : Path src ctl n s m t q) (edge : src.step t (ctl.move q) o u) :
    Path src ctl (n+1) s m u (ctl.update q o) := by
  induction p with
  | here => exact .next edge (.here ..)
  | next he _ ih => exact .next he (ih edge)

theorem reachableCert_iff {src : Source S A O} {e : Enumeration S A O}
    (rows : Corresponds src e) {ctl : Moore A O M} {cert : List (S × M)}
    {initial : List S} {m0 : M}
    (inv : CertificateInvariant e ctl cert) (start : ∀ s ∈ initial, (s,m0) ∈ cert)
    {t : S} {q : M} : (t,q) ∈ reachableCert e ctl cert initial m0 ↔
      ∃ s ∈ initial, ∃ n, Path src ctl n s m0 t q := by
  constructor
  · let P : Option (S × M) → Prop
        | none => True
        | some (t,q) => ∃ s ∈ initial, ∃ n, Path src ctl n s m0 t q
    have follow {p} (h : Reaches (nodes cert) (adjacent e ctl initial m0) none p) : P p := by
      induction h with
      | start => exact trivial
      | @step B D _ _ edge ih =>
        cases B with
        | none =>
          obtain ⟨s,hs,rfl⟩ := List.mem_map.mp edge
          exact ⟨s,hs,0,.here ..⟩
        | some pair =>
          obtain ⟨s,m⟩ := pair
          obtain ⟨⟨o,t⟩, he,rfl⟩ := List.mem_map.mp edge
          obtain ⟨u,hu,n,path⟩ := ih
          exact ⟨u,hu,n+1,path_snoc path ((rows.1 ..).mp he)⟩
    exact fun h => follow (mem_reachableCert.mp h)
  · have go {s t m q n} (p : Path src ctl n s m t q)
        (hs : (s,m) ∈ reachableCert e ctl cert initial m0) :
        (t,q) ∈ reachableCert e ctl cert initial m0 := by
      induction p with
      | here => exact hs
      | next edge _ ih => exact ih (step_reaches inv hs ((rows.1 ..).mpr edge))
    rintro ⟨s,hs,_,path⟩
    exact go path (seed_reaches hs (start s hs))

private theorem reachableCert_certifies {e : Enumeration S A O} {ctl : Moore A O M}
    {cert : List (S × M)} {initial : List S} {m0 : M} (live : initial ≠ [])
    (accepted : certifyInitial e ctl cert initial m0 = true) :
    certifyInitial e ctl (reachableCert e ctl cert initial m0) initial m0 = true := by
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ live
  have acceptedEach {s} (h : s ∈ initial) := (certify_iff ..).mp (certifyInitial_each accepted h)
  have inv := (acceptedEach hs).2
  apply certifyInitial_of_invariant
  · intro s m h
    exact ⟨(inv s m (reachableCert_subset h)).1, fun _ _ edge => step_reaches inv h edge⟩
  · exact fun s hs => seed_reaches hs (acceptedEach hs).1

/-- Minimum memory concerns only safety at the stated start, not equality of
output words with a baseline controller. -/
def SafeWithMemory (src : Source S A O) (b0 : List S) (k : Nat) : Prop :=
  ∃ (ctl : Moore A O (Fin k)) (m0 : Fin k), ∀ s ∈ b0, ∀ n, Safe src ctl n s m0

variable [DecidableEq O] {e : Enumeration S A O} {states initial : List S} {cmds : List A}

/-- A closed cover is a sufficient merge criterion. Only surviving modes are
numbered, and the certificate is then trimmed to actual reachable pairs. -/
theorem merge_certifies {src : Source S A O} (rows : Corresponds src e) {F : List (List S)}
    (good : Antichain.Profile e states cmds F) (closed : ClosedStates e states cmds)
    (live : initial ≠ []) (cover : Antichain.dominatedBy F initial = true) {k : Nat}
    (budget : F.length ≤ k) : ∃ q : Numbered S A O k,
      certifyInitial e q.ctl q.cert initial q.m0 = true ∧
      (∀ t i, (t,i) ∈ q.cert ↔ ∃ s ∈ initial, ∃ n, Path src q.ctl n s q.m0 t i) ∧
      ∀ s ∈ initial, ∀ n, Safe src q.ctl n s q.m0 := by
  obtain ⟨r,found⟩ := (Antichain.realize_some_iff good).mpr ⟨live,cover⟩
  obtain ⟨inv, start, present, slots, sub⟩ := Antichain.realize_invariant good closed found
  let bound := sub.length_le.trans budget
  let a := r.numberInto present bound
  have pass : certifyInitial e a.ctl a.cert initial a.m0 = true :=
    Result.numberInto_of_invariant inv start slots present bound
  let q := { a with cert := reachableCert e a.ctl a.cert initial a.m0 }
  have check : certifyInitial e q.ctl q.cert initial q.m0 = true := reachableCert_certifies live pass
  have init {s} (hs : s ∈ initial) := (certify_iff ..).mp (certifyInitial_each pass hs)
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ live
  exact ⟨q,check,fun _ _ => reachableCert_iff rows (init hs).2 (fun _ h => (init h).1),
    certifyInitial_sound rows _ _ check⟩

end SourceOracle.Synthesis
