import DA0
import Simulation

namespace Core3.DA0
open scoped SetRel

/-- The occupied edge pair at one remaining completion. -/
def DA3R1 (s t : DA0State) : Prop := s = edgeA ∧ t = edgeB

/-- At clean exhaustion only the recommendation is observable in the score. -/
def DA3R0 (s t : DA0State) : Prop :=
  s.budget = 0 ∧ t.budget = 0 ∧ s.slot = none ∧ t.slot = none ∧ recommends s.score = recommends t.score

def DA3Rel : SetRel DA0State DA0State := {st | DA3R1 st.1 st.2 ∨ DA3R0 st.1 st.2}

theorem edge_related : edgeA ~[DA3Rel] edgeB := Or.inl ⟨rfl,rfl⟩

theorem edgeA_reachable :
    StepTrace da0Step ⟨0,none,3⟩
      [(.arrival true,.admitted),(.service,.completed true false),(.arrival true,.admitted),
        (.service,.completed true false),(.arrival true,.admitted)] edgeA := by
  refine .cons (.admitted 0 2 true) (.cons (.service 0 2 true false) ?_)
  rw [show 0 + scoreDelta true false = -1 by decide]
  refine .cons (.admitted (-1) 1 true) (.cons (.service (-1) 1 true false) ?_)
  rw [show -1 + scoreDelta true false = -2 by decide]
  exact .cons (.admitted (-2) 0 true) (.nil edgeA)

theorem edgeB_reachable :
    StepTrace da0Step ⟨0,none,3⟩
      [(.arrival false,.admitted),(.service,.completed false true),(.arrival true,.admitted),
        (.service,.completed true false),(.arrival true,.admitted)] edgeB :=
  .cons (.admitted 0 2 false) (.cons (.service 0 2 false true)
    (.cons (.admitted 1 1 true) (.cons (.service 1 1 true false)
      (.cons (.admitted 0 0 true) (.nil edgeB)))))

private theorem zero_symm {s t} (h : DA3R0 s t) : DA3R0 t s :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.symm⟩

private theorem zero_forth {s t a o s'} (h : DA3R0 s t) (edge : da0Step s a o s') :
    ∃ t', da0Step t a o t' ∧ DA3R0 s' t' := by
  obtain ⟨x,qs,k⟩ := s
  obtain ⟨z,qt,l⟩ := t
  obtain ⟨hx,hz,hs,ht,rec⟩ := h
  change k = 0 at hx; change l = 0 at hz
  change qs = none at hs; change qt = none at ht
  subst k l qs qt
  have same : DA3R0 ⟨x,none,0⟩ ⟨z,none,0⟩ := ⟨rfl,rfl,rfl,rfl,rec⟩
  cases edge with
  | blockArrival _ _ p => exact ⟨_,.blockArrival z none p,same⟩
  | emptyService => exact ⟨_,.emptyService z 0,same⟩
  | blockFinish _ _ p => exact ⟨_,.blockFinish z none p,same⟩
  | query =>
    exact ⟨_,by rw [rec]; exact .query ⟨z,none,0⟩,same⟩

private theorem occupied_forth (x z : Int) (rec : recommends x = recommends z)
    (after : ∀ y, recommends (x + scoreDelta true y) = recommends (z + scoreDelta true y))
    {a o s'} (edge : da0Step ⟨x,some true,1⟩ a o s') :
    ∃ t', da0Step ⟨z,some true,1⟩ a o t' ∧
      ((s' = ⟨x,some true,1⟩ ∧ t' = ⟨z,some true,1⟩) ∨ DA3R0 s' t') := by
  cases edge with
  | refuse _ _ _ p => exact ⟨_,.refuse z 0 true p,Or.inl ⟨rfl,rfl⟩⟩
  | service _ _ _ y => exact ⟨_,.service z 0 true y,Or.inr ⟨rfl,rfl,rfl,rfl,after y⟩⟩
  | last_budget_conflict _ _ p => exact ⟨_,.last_budget_conflict z true p,Or.inl ⟨rfl,rfl⟩⟩
  | query =>
    exact ⟨_,by rw [rec]; exact .query ⟨z,some true,1⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem edge_after (y : Bool) :
    recommends (-2 + scoreDelta true y) = recommends (0 + scoreDelta true y) := by
  cases y <;> decide

theorem da3_bisim : Bisim da0Step da0Step pendingSafe pendingSafe DA3Rel := by
  apply bisim_iff_sims.mpr
  have valid {s t} (h : s ~[DA3Rel] t) : pendingSafe s ∧ pendingSafe t := by
    rcases h with ⟨rfl,rfl⟩ | h
    · exact ⟨Or.inr (by decide),Or.inr (by decide)⟩
    · exact ⟨Or.inl h.2.2.1,Or.inl h.2.2.2.1⟩
  constructor
  · refine ⟨valid,?_⟩
    intro s t a o s' h edge
    rcases h with ⟨rfl,rfl⟩ | h
    · exact occupied_forth (-2) 0 (by decide) edge_after edge
    · obtain ⟨t',ht,rel⟩ := zero_forth h edge
      exact ⟨t',ht,Or.inr rel⟩
  · refine ⟨fun h => (valid h).symm,?_⟩
    intro t s a o t' h edge
    change s ~[DA3Rel] t at h
    rcases h with ⟨rfl,rfl⟩ | h
    · obtain ⟨s',hs,rel⟩ := occupied_forth 0 (-2) (by decide) (fun y => (edge_after y).symm) edge
      exact ⟨s',hs,rel.elim (fun h => Or.inl h.symm) (fun h => Or.inr (zero_symm h))⟩
    · obtain ⟨s',hs,rel⟩ := zero_forth (zero_symm h) edge
      exact ⟨s',hs,Or.inr (zero_symm rel)⟩

theorem edge_trace_iff (word : List (DA0Cmd × DA0Obs)) :
    (∃ t, StepTrace da0Step edgeA word t) ↔ ∃ t, StepTrace da0Step edgeB word t := by
  obtain ⟨f,b⟩ := bisim_iff_sims.mp da3_bisim
  exact ⟨f.trace_inclusion edge_related word,b.trace_inclusion edge_related word⟩

/-- The bisimulation also respects the separately imposed control permissions
and the truth of every terminal report. -/
theorem da3_contract {s t} (h : s ~[DA3Rel] t) :
    (∀ a, da0Permitted s a ↔ da0Permitted t a) ∧
    (∀ d, da0Terminal s d ↔ da0Terminal t d) := by
  change DA3R1 s t ∨ DA3R0 s t at h
  rcases h with ⟨rfl,rfl⟩ | ⟨hs,ht,qs,qt,rec⟩
  · exact ⟨fun a => by cases a <;> rfl,fun d => by simp [da0Terminal,edgeA,edgeB]⟩
  · exact ⟨fun a => by cases a <;> simp [da0Permitted,hs,ht],
      fun d => by simp [da0Terminal,hs,ht,qs,qt,rec]⟩

end Core3.DA0
