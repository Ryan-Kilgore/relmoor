import OracleArena

namespace SourceOracle
open Core3

variable {G H : Arena.{u,v,w}} {M : Type x}

/-- Relational image of a finite certificate along a decidable state relation.
The target enumeration supplies state candidates, never observations or moves. -/
def transportCert (f : GameMap G H) [∀ s t, Decidable ((s,t) ∈ f.R)]
    (targets : List H.State) (cert : List (G.State × M)) : List (H.State × M) :=
  cert.flatMap fun (s,m) => (targets.filter fun t => decide ((s,t) ∈ f.R)).map fun t => (t,m)

theorem mem_transportCert (f : GameMap G H) [∀ s t, Decidable ((s,t) ∈ f.R)]
    {targets : List H.State} {cert : List (G.State × M)} {t : H.State} {m : M} :
    (t,m) ∈ transportCert f targets cert ↔
      t ∈ targets ∧ ∃ s, (s,m) ∈ cert ∧ (s,t) ∈ f.R := by
  simp only [transportCert, List.mem_flatMap, Prod.exists, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨s,q,hc,t',⟨ht,hr⟩,rfl,rfl⟩
    exact ⟨ht,s,hc,hr⟩
  · rintro ⟨ht,s,hc,hr⟩
    exact ⟨s,m,hc,t,⟨ht,hr⟩,rfl,rfl⟩

/-- The transported checker accepts under exact source and target rows, a
finite cover of target valid states, and relational coverage at initialization.
There is no search for a new controller or memory numbering. -/
theorem transport_certify (f : GameMap G H) [∀ s t, Decidable ((s,t) ∈ f.R)]
    [DecidableEq G.State] [DecidableEq H.State] [DecidableEq M]
    {eg : Enumeration G.State G.Cmd G.Obs} {eh : Enumeration H.State H.Cmd H.Obs}
    (hg : Corresponds G.asSource eg) (hh : Corresponds H.asSource eh)
    (ctl : Moore G.Cmd G.Obs M) (cert : List (G.State × M))
    {initial : List G.State} {m0 : M} (live : initial ≠ [])
    (passed : certifyInitial eg ctl cert initial m0 = true)
    (targets : List H.State) (covers : ∀ t, H.valid t → t ∈ targets)
    (targetInitial : List H.State)
    (related : ∀ t ∈ targetInitial, ∃ s ∈ initial, (s,t) ∈ f.R) :
    certifyInitial eh (ctl.mapGame f) (transportCert f targets cert) targetInitial m0 = true := by
  have accepted {s} (h : s ∈ initial) :=
    (certify_iff eg ctl cert s m0).mp (certifyInitial_each passed h)
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ live
  have inv := (accepted hs).2
  apply certifyInitial_of_invariant
  · intro t m hm
    obtain ⟨_,s,hc,hr⟩ := (mem_transportCert f).mp hm
    obtain ⟨srcReady, srcStep⟩ := inv s m hc
    have ready : G.Ready s (ctl.move m) := (readyTest_iff hg _ _).mp srcReady
    exact ⟨(readyTest_iff hh _ _).mpr (f.ready hr ready), fun o t' edge => by
      obtain ⟨s', matchEdge, matchState⟩ := f.back hr ready ((hh.1 ..).mp edge)
      exact (mem_transportCert f).mpr ⟨covers t' (f.valid_dom matchState).2, s',
        srcStep _ _ ((hg.1 ..).mpr matchEdge), matchState⟩⟩
  · intro t ht
    obtain ⟨s,hs,hr⟩ := related t ht
    exact (mem_transportCert f).mpr ⟨covers t (f.valid_dom hr).2, s, (accepted hs).1, hr⟩

end SourceOracle
