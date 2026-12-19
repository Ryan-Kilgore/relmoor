import Spine

namespace Core3
open scoped SetRel
universe u v w x

/-- A forward simulation preserves each labeled transition and its endpoint. -/
structure Sim {S : Type u} {T : Type x} {A : Type v} {O : Type w}
    (m : Step S A O) (n : Step T A O) (validS : S → Prop) (validT : T → Prop)
    (R : SetRel S T) : Prop where
  valid_dom : ∀ {s t}, s ~[R] t → validS s ∧ validT t
  forth : ∀ {s t a o s'}, s ~[R] t → m s a o s' →
    ∃ t', n t a o t' ∧ s' ~[R] t'

/-- A finite execution retains the labels and final state together. -/
inductive StepTrace {S : Type u} {A : Type v} {O : Type w} (m : Step S A O) :
    S → List (A × O) → S → Prop where
  | nil (s) : StepTrace m s [] s
  | cons {s s' t a o word} : m s a o s' → StepTrace m s' word t →
      StepTrace m s ((a,o) :: word) t

theorem Sim.trace {S : Type u} {T : Type x} {A : Type v} {O : Type w}
    {m : Step S A O} {n : Step T A O} {validS : S → Prop} {validT : T → Prop}
    {R : SetRel S T} (h : Sim m n validS validT R)
    {s s' : S} {t : T} {word : List (A × O)}
    (hr : s ~[R] t) (ht : StepTrace m s word s') :
    ∃ t', StepTrace n t word t' ∧ s' ~[R] t' := by
  induction ht generalizing t with
  | nil => exact ⟨t, .nil t, hr⟩
  | cons edge path ih =>
    obtain ⟨t₁, edge', rel⟩ := h.forth hr edge
    obtain ⟨t₂, path', rel'⟩ := ih rel
    exact ⟨t₂, .cons edge' path', rel'⟩

/-- Forgetting endpoints gives finite trace language inclusion. -/
theorem Sim.trace_inclusion {S : Type u} {T : Type x} {A : Type v} {O : Type w}
    {m : Step S A O} {n : Step T A O} {validS : S → Prop} {validT : T → Prop}
    {R : SetRel S T} (h : Sim m n validS validT R) {s : S} {t : T}
    (hr : s ~[R] t) (word : List (A × O)) :
    (∃ s', StepTrace m s word s') → ∃ t', StepTrace n t word t' := by
  rintro ⟨s', ht⟩
  obtain ⟨t', ht', _⟩ := h.trace hr ht
  exact ⟨t', ht'⟩

/-- Strong bisimulation is the conjunction of forward simulations on a relation
and its converse, including validity on both sides. -/
structure Bisim {S : Type u} {T : Type x} {A : Type v} {O : Type w}
    (m : Step S A O) (n : Step T A O) (validS : S → Prop) (validT : T → Prop)
    (R : SetRel S T) : Prop where
  valid_dom : ∀ {s t}, s ~[R] t → validS s ∧ validT t
  forth : ∀ {s t a o s'}, s ~[R] t → m s a o s' →
    ∃ t', n t a o t' ∧ s' ~[R] t'
  back : ∀ {s t a o t'}, s ~[R] t → n t a o t' →
    ∃ s', m s a o s' ∧ s' ~[R] t'

theorem bisim_iff_sims {S : Type u} {T : Type x} {A : Type v} {O : Type w}
    {m : Step S A O} {n : Step T A O} {validS : S → Prop} {validT : T → Prop}
    {R : SetRel S T} :
    Bisim m n validS validT R ↔ Sim m n validS validT R ∧ Sim n m validT validS R.inv := by
  constructor
  · intro h
    exact ⟨⟨h.valid_dom, h.forth⟩, ⟨fun r => (h.valid_dom r).symm, h.back⟩⟩
  · rintro ⟨h, k⟩
    exact ⟨h.valid_dom, h.forth, k.forth⟩

/-- An arena whose state, command and observation types are explicit. -/
def stepArena {S : Type u} {A : Type v} {O : Type w} (m : Step S A O)
    (valid : S → Prop) (closed : ∀ {s a o t}, valid s → m s a o t → valid t)
    (allow : S → Set A) : Arena.{u,v,w} :=
  ⟨S, A, O, m, valid, closed, allow⟩

/-- When labels are unchanged, a game map and a forward simulation give
bisimulation exactly when target transitions imply source readiness. Conversely,
target permission at related ready states turns a bisimulation into a game map. -/
theorem bisim_iff_sim_and_gameMap {S T : Type u} {A : Type v} {O : Type w}
    (m : Step S A O) (n : Step T A O) (vs : S → Prop) (vt : T → Prop)
    (cs : ∀ {s a o t}, vs s → m s a o t → vs t)
    (ct : ∀ {s a o t}, vt s → n s a o t → vt t)
    (ps : S → Set A) (pt : T → Set A) (R : SetRel S T)
    (source_ready : ∀ {s t a o t'}, s ~[R] t → n t a o t' →
      (stepArena m vs cs ps).Ready s a)
    (target_permission : ∀ {s t a}, s ~[R] t →
      (stepArena m vs cs ps).Ready s a → a ∈ pt t) :
    Bisim m n vs vt R ↔
      Sim m n vs vt R ∧
        ∃ f : GameMap (stepArena m vs cs ps) (stepArena n vt ct pt),
          f.R = R ∧ f.send = id ∧ f.read = (fun _ o => o) := by
  constructor
  · intro h
    refine ⟨⟨h.valid_dom, h.forth⟩, ⟨{ R := R, send := id, read := fun _ o => o, valid_dom := h.valid_dom, ready := ?_, back := ?_ }, rfl, rfl, rfl⟩⟩
    · intro s t a hr ready
      obtain ⟨o, s', edge⟩ := ready.2
      obtain ⟨t', edge', _⟩ := h.forth hr edge
      exact ⟨target_permission hr ready, o, t', edge'⟩
    · intro s t a o t' hr _ edge
      exact h.back hr edge
  · rintro ⟨sim, f, rfl, send, read⟩
    refine ⟨sim.valid_dom, sim.forth, ?_⟩
    intro s t a o t' hr edge
    have ready := source_ready hr edge
    have edge' : n t (f.send a) o t' := by rw [send]; exact edge
    obtain ⟨s', hs, rel⟩ := f.back hr ready edge'
    rw [read] at hs
    exact ⟨s', hs, rel⟩

/-- The graph of a total deterministic transition function. -/
def graph {S : Type u} {A : Type v} {O : Type w} (f : S → A → O × S) : Step S A O :=
  fun s a o t => f s a = (o,t)

/-- Deterministic matching preserves the output and relates the successors. -/
def Match {S : Type u} {T : Type x} {A : Type v} {O : Type w}
    (f : S → A → O × S) (g : T → A → O × T) (R : SetRel S T) : Prop :=
  ∀ s t, s ~[R] t → ∀ a, (f s a).1 = (g t a).1 ∧ (f s a).2 ~[R] (g t a).2

theorem graph_sim_iff_match {S : Type u} {T : Type x} {A : Type v} {O : Type w}
    {f : S → A → O × S} {g : T → A → O × T} {R : SetRel S T}
    {validS : S → Prop} {validT : T → Prop}
    (valid : ∀ {s t}, s ~[R] t → validS s ∧ validT t) :
    Sim (graph f) (graph g) validS validT R ↔ Match f g R := by
  constructor
  · intro h s t hr a
    obtain ⟨t', edge, rel⟩ := h.forth hr (show graph f s a (f s a).1 (f s a).2 from (Prod.eta _).symm)
    have eo := congrArg Prod.fst edge
    have et := congrArg Prod.snd edge
    exact ⟨eo.symm, et.symm ▸ rel⟩
  · intro h
    refine ⟨valid, ?_⟩
    intro s t a o s' hr edge
    obtain ⟨eo, rel⟩ := h s t hr a
    have es := congrArg Prod.snd edge
    have ef := congrArg Prod.fst edge
    refine ⟨(g t a).2, ?_, ?_⟩
    · exact Prod.ext (eo.symm.trans ef) rfl
    · simpa only [es] using rel

/-- Total deterministic graphs with all commands permitted. -/
def graphArena {S : Type u} {A : Type v} {O : Type w} (f : S → A → O × S) :
    Arena.{u,v,w} :=
  stepArena (graph f) (fun _ => True) (by intros; trivial) (fun _ => Set.univ)

/-- With identity command and observation labels, game maps between total,
always-permitted deterministic graphs are exactly deterministic matches. -/
theorem graph_gameMap_iff_match {S T : Type u} {A : Type v} {O : Type w}
    (f : S → A → O × S) (g : T → A → O × T) (R : SetRel S T) :
    (∃ k : GameMap (graphArena f) (graphArena g),
      k.R = R ∧ k.send = id ∧ k.read = (fun _ o => o)) ↔ Match f g R := by
  constructor
  · rintro ⟨k, rfl, send, read⟩
    intro s t hr a
    have ready : (graphArena f).Ready s a :=
      ⟨Set.mem_univ _, (f s a).1, (f s a).2, (Prod.eta _).symm⟩
    have edge : graph g t (k.send a) (g t a).1 (g t a).2 := by
      rw [send]
      exact (Prod.eta _).symm
    obtain ⟨s', hs, rel⟩ := k.back hr ready edge
    rw [read] at hs
    have eo := congrArg Prod.fst hs
    have es := congrArg Prod.snd hs
    exact ⟨eo, es.symm ▸ rel⟩
  · intro match'
    refine ⟨{ R := R, send := id, read := fun _ o => o, valid_dom := ?_, ready := ?_, back := ?_ }, rfl, rfl, rfl⟩
    · intro s t hr
      exact ⟨trivial, trivial⟩
    · intro s t a hr ready
      exact ⟨Set.mem_univ _, (g t a).1, (g t a).2, (Prod.eta _).symm⟩
    · intro s t a o t' hr ready edge
      change g t a = (o, t') at edge
      obtain ⟨eo, rel⟩ := match' s t hr a
      have ef := congrArg Prod.fst edge
      have et : (g t a).2 = t' := congrArg Prod.snd edge
      refine ⟨(f s a).2, ?_, ?_⟩
      · exact Prod.ext (eo.trans ef) rfl
      · change (f s a).2 ~[R] t'
        rw [← et]
        exact rel

namespace Reporting

/-- G reports false forever. -/
def G : Arena where
  State := Unit
  Cmd := Unit
  Obs := Bool
  step := fun _ _ o _ => o = false
  valid := fun _ => True
  closed := by intros; trivial
  allow := fun _ => Set.univ

/-- H may report false and loop, or report true and stop. -/
def H : Arena where
  State := Bool
  Cmd := Unit
  Obs := Bool
  step := fun s _ o t => s = false ∧ ((o = false ∧ t = false) ∨ (o = true ∧ t = true))
  valid := fun _ => True
  closed := by intros; trivial
  allow := fun s => if s = false then Set.univ else ∅

def loopRel : SetRel G.State H.State := {p | p.2 = false}

theorem forward : ∃ R : SetRel G.State H.State,
    ((), false) ∈ R ∧ Sim G.step H.step G.valid H.valid R := by
  refine ⟨loopRel, rfl, ⟨?_, ?_⟩⟩
  · intro s t hr; exact ⟨trivial, trivial⟩
  · intro s t a o s' hr edge
    refine ⟨false, ?_, rfl⟩
    exact ⟨hr, Or.inl ⟨edge, rfl⟩⟩

theorem not_reverse : ¬ ∃ R : SetRel H.State G.State,
    (false, ()) ∈ R ∧ Sim H.step G.step H.valid G.valid R := by
  rintro ⟨R, hr, sim⟩
  have edge : H.step false () true true := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨t, ht, _⟩ := sim.forth hr edge
  have : true = false := ht
  cases this

theorem reverse_gameMap : ∃ f : GameMap H G, (false, ()) ∈ f.R := by
  refine ⟨{ R := {p | p.1 = false}, send := fun _ => (), read := fun _ _ => false, valid_dom := ?_, ready := ?_, back := ?_ }, rfl⟩
  · intro s t hr; exact ⟨trivial, trivial⟩
  · intro s t a hr ready
    exact ⟨Set.mem_univ _, false, (), rfl⟩
  · intro s t a o t' hr ready edge
    exact ⟨false, ⟨hr, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩

theorem not_forward_gameMap : ¬ ∃ f : GameMap G H, ((), false) ∈ f.R := by
  rintro ⟨f, hr⟩
  have ready : G.Ready () () := ⟨Set.mem_univ _, false, (), rfl⟩
  have edge : H.step false (f.send ()) true true := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨s', _, rel⟩ := f.back hr ready edge
  have ready' : G.Ready s' () := ⟨Set.mem_univ _, false, (), rfl⟩
  obtain ⟨_, o, t', impossible⟩ := f.ready rel ready'
  have : true = false := impossible.1
  cases this

end Reporting
end Core3
