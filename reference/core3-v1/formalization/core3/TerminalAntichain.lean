import TerminalSynthesis
import Antichain

namespace SourceOracle.Synthesis.Terminal.Antichain

open SourceOracle.Synthesis.Antichain

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states : List S} {cmds : List A} {diags : List D}

/-- Each report covers precisely the states for which it is valid. -/
def ceilings (e : TermEnum S A O D) (states : List S) (diags : List D) : List (List S) :=
  pruneMax ((diags.map (fun d => states.filter (fun s => e.terminal s d))).filter
    (fun B => !B.isEmpty))

private def stepWith (e : TermEnum S A O D) (states : List S) (cmds : List A)
    (stops ac : List (List S)) : List (List S) :=
  pruneMax (stops ++ cmds.flatMap (fun a => cpre e.toEnumeration states a ac))

def step (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (ac : List (List S)) : List (List S) :=
  stepWith e states cmds (ceilings e states diags) ac

/-- Runtime iteration uses only antichain predecessors, not a powerset. -/
def winning (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D) : List (List S) :=
  let stops := ceilings e states diags
  iterate (stepWith e states cmds stops) (2 ^ states.dedup.length) (pruneMax [states])

theorem winning_no_diags (e : TermEnum S A O D) (states : List S) (cmds : List A) :
    winning e states cmds [] = SourceOracle.Synthesis.Antichain.winning e.toEnumeration states cmds := rfl

omit [DecidableEq O] in
theorem ceilings_valid (B : List S) (h : B ∈ ceilings e states diags) :
    B ∈ allNonemptyBeliefs states := by
  have hm := List.mem_filter.mp (pruneMax_subset _ h)
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm.1
  exact mem_allNonemptyBeliefs.mpr ⟨canonical_of_filter (canonical_self states) _,
    pruneMax_nonempty _ _ h⟩

omit [DecidableEq O] in
theorem ceilings_iff {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (ceilings e states diags) B = true ↔
      ∃ d ∈ diags, ∀ s ∈ B, e.terminal s d = true := by
  have hn := (mem_allNonemptyBeliefs.mp hB).2
  rw [ceilings, pruneMax_dom _ _ hn, dominatedBy_iff]
  constructor
  · rintro ⟨C, hC, sub⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hC).1
    exact ⟨d, hd, fun s hs => (List.mem_filter.mp (sub hs)).2⟩
  · rintro ⟨d, hd, term⟩
    have sub : B ⊆ states.filter (fun s => e.terminal s d) := by
      intro s hs
      exact List.mem_filter.mpr ⟨(mem_canon.mp ((mem_allNonemptyBeliefs.mp hB).1.symm ▸ hs)).1, term s hs⟩
    have ne : states.filter (fun s => e.terminal s d) ≠ [] := by
      intro he
      exact hn (List.subset_nil.mp (he ▸ sub))
    refine ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩, sub⟩
    rw [List.isEmpty_eq_false_iff.mpr ne]
    rfl

theorem step_valid (ac : List (List S)) :
    ∀ B ∈ step e states cmds diags ac, B ∈ allNonemptyBeliefs states := by
  intro B h
  have hm := List.mem_append.mp (pruneMax_subset _ h)
  rcases hm with hc | hc
  · exact ceilings_valid B hc
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hc
    exact cpre_valid e.toEnumeration states a ac B ha

theorem step_iff (closed : ClosedStates e.toEnumeration states cmds) {ac : List (List S)}
    {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (step e states cmds diags ac) B = true ↔
      CanWin e states cmds diags (fun C => dominatedBy ac C = true) B := by
  rw [step, stepWith, pruneMax_dom _ _ (mem_allNonemptyBeliefs.mp hB).2]
  constructor
  · intro h
    obtain ⟨C, hc, sub⟩ := dominatedBy_iff.mp h
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ((ceilings_iff hB).mp (dominatedBy_iff.mpr ⟨C, hc, sub⟩))
    · obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
      exact Or.inr ⟨a, ha, (cpre_iff e.toEnumeration states B a ac hB
        (fun s hs => closed s hs a ha)).mp (dominatedBy_iff.mpr ⟨C, hca, sub⟩)⟩
  · intro h
    rcases h with stop | ⟨a, ha, cont⟩
    · obtain ⟨C, hc, sub⟩ := dominatedBy_iff.mp ((ceilings_iff hB).mpr stop)
      exact dominatedBy_iff.mpr ⟨C, List.mem_append.mpr (Or.inl hc), sub⟩
    · obtain ⟨C, hc, sub⟩ := dominatedBy_iff.mp
        ((cpre_iff e.toEnumeration states B a ac hB (fun s hs => closed s hs a ha)).mpr cont)
      exact dominatedBy_iff.mpr ⟨C, List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a, ha, hc⟩)), sub⟩

private theorem step_mono (closed : ClosedStates e.toEnumeration states cmds) (lo hi : List (List S))
    (incl : ∀ B ∈ allNonemptyBeliefs states, dominatedBy lo B = true → dominatedBy hi B = true) :
    ∀ B ∈ allNonemptyBeliefs states,
      dominatedBy (step e states cmds diags lo) B = true →
      dominatedBy (step e states cmds diags hi) B = true := by
  intro B hB h
  rcases (step_iff closed hB).mp h with stop | ⟨a, ha, ready, post⟩
  · exact (step_iff closed hB).mpr (Or.inl stop)
  · exact (step_iff closed hB).mpr (Or.inr ⟨a, ha, ready, fun o hn =>
      incl _ (mem_allNonemptyBeliefs.mpr ⟨postList_canonical .., hn⟩) (post o hn)⟩)

private theorem winning_postfixed (closed : ClosedStates e.toEnumeration states cmds) :
    (∀ B ∈ winning e states cmds diags, B ∈ allNonemptyBeliefs states) ∧
    ∀ B ∈ allNonemptyBeliefs states, dominatedBy (winning e states cmds diags) B = true →
      dominatedBy (step e states cmds diags (winning e states cmds diags)) B = true := by
  exact iterate_top_postfixed (step e states cmds diags) step_valid (step_mono closed)

theorem winning_valid (closed : ClosedStates e.toEnumeration states cmds) {B : List S}
    (h : B ∈ winning e states cmds diags) : B ∈ allNonemptyBeliefs states :=
  (winning_postfixed closed).1 B h

theorem winning_pairwise (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D) :
    (winning e states cmds diags).Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B) := by
  have aux (n : Nat) (ac : List (List S)) (h : ac.Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B)) :
      (iterate (step e states cmds diags) n ac).Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B) := by
    induction n generalizing ac with
    | zero => exact h
    | succ n ih =>
      simp only [iterate]
      split
      · exact h
      · exact ih _ (pruneMax_pairwise _)
  exact aux _ _ (pruneMax_pairwise _)

theorem winning_closed (closed : ClosedStates e.toEnumeration states cmds) {B : List S}
    (h : B ∈ winning e states cmds diags) :
    CanWin e states cmds diags (fun C => dominatedBy (winning e states cmds diags) C = true) B := by
  have valid := winning_valid closed h
  apply (step_iff closed valid).mp
  exact (winning_postfixed closed).2 _ valid (dominatedBy_iff.mpr ⟨B, h, List.Subset.refl _⟩)

/-- The antichain represents exactly the greatest explicit winning downset. -/
theorem winning_iff (closed : ClosedStates e.toEnumeration states cmds) {B : List S}
    (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (winning e states cmds diags) B = true ↔ B ∈ win e states cmds diags := by
  constructor
  · let P := fun C => C ∈ allNonemptyBeliefs states ∧ dominatedBy (winning e states cmds diags) C = true
    intro hd
    apply win_contains P (fun _ h => h.1) _ B ⟨hB, hd⟩
    rintro C ⟨hC, dom⟩
    rcases (step_iff closed hC).mp ((winning_postfixed closed).2 C hC dom) with stop | ⟨a, ha, ready, post⟩
    · exact Or.inl stop
    · exact Or.inr ⟨a, ha, ready, fun o hn => ⟨mem_allNonemptyBeliefs.mpr ⟨postList_canonical .., hn⟩, post o hn⟩⟩
  · have base {C} (h : C ∈ win e states cmds diags) := (win_sublist e states cmds diags).subset h
    apply iterate_preserves (B := (· ∈ win e states cmds diags)) (next := step e states cmds diags) _ _ _
      (fun _ h => top_dominates (base h)) B
    intro ac ih C h
    rcases win_moves h with stop | ⟨a, ha, ready, post⟩
    · exact (step_iff closed (base h)).mpr (Or.inl stop)
    · exact (step_iff closed (base h)).mpr (Or.inr ⟨a, ha, ready, fun o hn => ih _ (post o hn)⟩)

end SourceOracle.Synthesis.Terminal.Antichain
