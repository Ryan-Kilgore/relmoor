import TerminalAntichain
import ProgressLayers

namespace SourceOracle.Synthesis.Terminal.AntichainProgress

open SourceOracle.Synthesis.Antichain

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states : List S} {cmds : List A} {diags : List D}

/-- Start with terminal ceilings, then add only the current command predecessors. -/
def grow (e : TermEnum S A O D) (states : List S) (cmds : List A)
    (ac : List (List S)) : List (List S) :=
  pruneMax (ac ++ cmds.flatMap (fun a => cpre e.toEnumeration states a ac))

def layers (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D) :
    List (List (List S)) :=
  Progress.recordLayers (grow e states cmds) coveredBy (2 ^ states.dedup.length)
    (Terminal.Antichain.ceilings e states diags)

def winning (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D) :
    List (List S) :=
  (layers e states cmds diags).getLast?.getD []

private theorem layers_nonempty : layers e states cmds diags ≠ [] :=
  Progress.recordLayers_nonempty _ _ _ _

theorem layers_last : (layers e states cmds diags).getLast? = some (winning e states cmds diags) := by
  rw [winning, List.getLast?_eq_some_getLast layers_nonempty, Option.getD_some]

theorem grow_valid {ac : List (List S)}
    (valid : ∀ B ∈ ac, B ∈ allNonemptyBeliefs states) :
    ∀ B ∈ grow e states cmds ac, B ∈ allNonemptyBeliefs states := by
  intro B h
  rcases List.mem_append.mp (pruneMax_subset _ h) with hc | hc
  · exact valid B hc
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hc
    exact cpre_valid e.toEnumeration states a ac B ha

theorem grow_iff (closed : ClosedStates e.toEnumeration states cmds)
    {ac : List (List S)} {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (grow e states cmds ac) B = true ↔ dominatedBy ac B = true ∨
      ∃ a ∈ cmds, (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
        ∀ o, postList e.toEnumeration states B a o ≠ [] →
          dominatedBy ac (postList e.toEnumeration states B a o) = true := by
  rw [grow, pruneMax_dom _ _ (mem_allNonemptyBeliefs.mp hB).2]
  constructor
  · intro h
    obtain ⟨C,hC,sub⟩ := dominatedBy_iff.mp h
    rcases List.mem_append.mp hC with old | new
    · exact Or.inl (dominatedBy_iff.mpr ⟨C,old,sub⟩)
    · obtain ⟨a,ha,hpre⟩ := List.mem_flatMap.mp new
      exact Or.inr ⟨a,ha,(cpre_iff e.toEnumeration states B a ac hB
        (fun s hs => closed s hs a ha)).mp (dominatedBy_iff.mpr ⟨C,hpre,sub⟩)⟩
  · rintro (old | ⟨a,ha,cmd⟩)
    · obtain ⟨C,hC,sub⟩ := dominatedBy_iff.mp old
      exact dominatedBy_iff.mpr ⟨C, List.mem_append.mpr (Or.inl hC),sub⟩
    · obtain ⟨C,hC,sub⟩ := dominatedBy_iff.mp
        ((cpre_iff e.toEnumeration states B a ac hB (fun s hs => closed s hs a ha)).mpr cmd)
      exact dominatedBy_iff.mpr ⟨C, List.mem_append.mpr
        (Or.inr (List.mem_flatMap.mpr ⟨a,ha,hC⟩)), sub⟩

private def Valid (states : List S) (ac : List (List S)) : Prop :=
  ∀ B ∈ ac, B ∈ allNonemptyBeliefs states

private def LeFamily (states : List S) (lo hi : List (List S)) : Prop :=
  ∀ B ∈ allNonemptyBeliefs states, dominatedBy lo B = true → dominatedBy hi B = true

private theorem covered_sem {lo hi : List (List S)} (valid : Valid states lo) :
    coveredBy lo hi = true ↔ LeFamily states lo hi := by
  rw [coveredBy, List.all_eq_true]
  constructor
  · intro h B _ hb
    obtain ⟨C, hc, bc⟩ := dominatedBy_iff.mp hb
    obtain ⟨D, hd, cd⟩ := dominatedBy_iff.mp (h C hc)
    exact dominatedBy_iff.mpr ⟨D, hd, List.Subset.trans bc cd⟩
  · intro h B hb
    exact h B (valid B hb) (dominatedBy_iff.mpr ⟨B, hb, List.Subset.refl _⟩)


theorem ceilings_layer_zero {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (Terminal.Antichain.ceilings e states diags) B = true ↔
      B ∈ Progress.lfpLayer e states cmds diags 0 := by
  rw [Terminal.Antichain.ceilings_iff hB, Progress.mem_lfpLayer_zero]
  exact ⟨fun h => ⟨hB, h⟩, fun h => h.2⟩

theorem grow_layer_succ (closed : ClosedStates e.toEnumeration states cmds)
    {ac : List (List S)} {n : Nat}
    (rep : ∀ B ∈ allNonemptyBeliefs states,
      dominatedBy ac B = true ↔ B ∈ Progress.lfpLayer e states cmds diags n)
    {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (grow e states cmds ac) B = true ↔
      B ∈ Progress.lfpLayer e states cmds diags (n+1) := by
  rw [grow_iff closed hB, Progress.mem_lfpLayer_succ]
  constructor
  · intro h
    refine ⟨hB, ?_⟩
    rcases h with old | ⟨a, ha, ready, post⟩
    · exact (Progress.mem_lfpLayer_succ.mp (Progress.lfpLayer_step ((rep B hB).mp old))).2
    · exact Or.inr ⟨a, ha, ready, fun o hn =>
        (rep _ (mem_allNonemptyBeliefs.mpr ⟨postList_canonical .., hn⟩)).mp (post o hn)⟩
  · rintro ⟨_, stop | ⟨a, ha, ready, post⟩⟩
    · exact Or.inl ((rep B hB).mpr (Progress.lfpLayer_mono (Nat.zero_le n)
        (Progress.mem_lfpLayer_zero.mpr ⟨hB,stop⟩)))
    · exact Or.inr ⟨a, ha, ready, fun o hn =>
        (rep _ (mem_allNonemptyBeliefs.mpr ⟨postList_canonical .., hn⟩)).mpr (post o hn)⟩

private def Represents (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (ac : List (List S)) (n : Nat) : Prop :=
  Valid states ac ∧ ∀ B ∈ allNonemptyBeliefs states,
    dominatedBy ac B = true ↔ B ∈ Progress.lfpLayer e states cmds diags n

private theorem base_rep :
    Represents e states cmds diags (Terminal.Antichain.ceilings e states diags) 0 :=
  ⟨Terminal.Antichain.ceilings_valid, fun _ h => ceilings_layer_zero h⟩

private theorem grow_rep (closed : ClosedStates e.toEnumeration states cmds) (ac : List (List S))
    (n : Nat) (rep : Represents e states cmds diags ac n) :
    Represents e states cmds diags (grow e states cmds ac) (n+1) :=
  ⟨grow_valid rep.1, fun _ h => grow_layer_succ closed rep.2 h⟩

private theorem covered_eq (closed : ClosedStates e.toEnumeration states cmds) (ac : List (List S))
    (n : Nat) (rep : Represents e states cmds diags ac n) :
    coveredBy (grow e states cmds ac) ac = true ↔
      Progress.lfpLayer e states cmds diags (n+1) = Progress.lfpLayer e states cmds diags n := by
  have next := grow_rep closed ac n rep
  rw [covered_sem next.1]
  constructor
  · intro covers
    apply Progress.lfpLayer_eq_of_reverse
    intro B h
    have valid := Progress.lfpLayer_valid h
    exact (rep.2 _ valid).mp (covers _ valid ((next.2 _ valid).mpr h))
  · intro eq B valid h
    exact (rep.2 _ valid).mpr (eq ▸ (next.2 _ valid).mp h)

private theorem indexed_rep (closed : ClosedStates e.toEnumeration states cmds)
    {i : Nat} {F : List (List S)} (h : (layers e states cmds diags)[i]? = some F) :
    Represents e states cmds diags F i := by
  simpa only [Nat.zero_add] using
    Progress.recordLayers_indexed _ _ _ (grow_rep closed) _ 0 _ base_rep h

theorem layers_indexed (closed : ClosedStates e.toEnumeration states cmds)
    {i : Nat} {F : List (List S)} (h : (layers e states cmds diags)[i]? = some F)
    {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy F B = true ↔ B ∈ Progress.lfpLayer e states cmds diags i :=
  (indexed_rep closed h).2 B hB

theorem layers_valid (closed : ClosedStates e.toEnumeration states cmds)
    {F : List (List S)} (hF : F ∈ layers e states cmds diags) :
    ∀ B ∈ F, B ∈ allNonemptyBeliefs states := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hF
  exact (indexed_rep closed hi).1

/-- Saturation does not enumerate the represented downset. Its strict growth
is measured only in the proof by the equal explicit layer's cardinality. -/
theorem winning_iff (closed : ClosedStates e.toEnumeration states cmds)
    {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (winning e states cmds diags) B = true ↔ B ∈ Progress.lfpWin e states cmds diags := by
  have bound : (allNonemptyBeliefs states).length ≤ 2 ^ states.dedup.length := by
    unfold allNonemptyBeliefs
    exact (List.length_filter_le ..).trans (by rw [List.length_map, List.length_sublists])
  obtain ⟨F,j,hF,_,rep,fix⟩ := Progress.recordLayers_last _ _ _
    (grow_rep closed) (covered_eq closed) (2 ^ states.dedup.length) 0 _ base_rep
    (bound.trans (Nat.le_add_left ..))
  have eq : F = winning e states cmds diags := by
    change (layers e states cmds diags).getLast? = some F at hF
    rw [layers_last, Option.some.injEq] at hF
    exact hF.symm
  rw [← eq, (rep.2 _ hB), Progress.lfpLayer_eq_lfpWin_of_fix fix]

end SourceOracle.Synthesis.Terminal.AntichainProgress
