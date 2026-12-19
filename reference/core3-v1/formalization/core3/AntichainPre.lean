import AntichainBasis

namespace SourceOracle.Synthesis.Antichain

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]

def readyStates (e : Enumeration S A O) (states : List S) (a : A) : List S :=
  states.filter fun s => readyTest (e.permitted s a) (e.successors s a)

def obsOf (e : Enumeration S A O) (B : List S) (a : A) : List O :=
  ((B.flatMap fun s => e.successors s a).map Prod.fst).eraseDups

omit [DecidableEq S] in
theorem mem_obsOf {e : Enumeration S A O} {B : List S} {a : A} {o : O} :
    o ∈ obsOf e B a ↔ ∃ s ∈ B, ∃ t, (o, t) ∈ e.successors s a := by
  simp only [obsOf, List.mem_eraseDups, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨r, t⟩, ⟨s, hs, he⟩, hr⟩
    change r = o at hr
    subst r
    exact ⟨s, hs, t, he⟩
  · rintro ⟨s, hs, t, he⟩
    exact ⟨(o, t), ⟨s, hs, he⟩, rfl⟩

private def meetCandidate (e : Enumeration S A O) (a : A) (o : O) (C D : List S) : List S :=
  C.filter fun s => (e.successors s a).all fun p => p.1 != o || decide (p.2 ∈ D)

private def meetReport (e : Enumeration S A O) (a : A)
    (ac ceilings : List (List S)) (o : O) : List (List S) :=
  ceilings.foldr (fun C acc =>
    ac.foldr (fun D => insertMax (meetCandidate e a o C D)) acc) []

private theorem prune_append_fold (xs ys : List (List S)) :
    pruneMax (xs ++ ys) = xs.foldr insertMax (pruneMax ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, pruneMax, List.foldr_cons, ih]

-- The list of all pairwise candidates is used only in the proof.
private theorem meetReport_eq (e : Enumeration S A O) (a : A)
    (ac ceilings : List (List S)) (o : O) :
    meetReport e a ac ceilings o = pruneMax (ceilings.flatMap fun C => ac.map (meetCandidate e a o C)) := by
  induction ceilings with
  | nil => rfl
  | cons C rest ih =>
    change ac.foldr (fun D => insertMax (meetCandidate e a o C D)) (meetReport e a ac rest o) = _
    rw [List.flatMap_cons, prune_append_fold, List.foldr_map, ← ih]

def cpre (e : Enumeration S A O) (states : List S) (a : A)
    (ac : List (List S)) : List (List S) :=
  if ac.isEmpty then []
  else
    let ready := readyStates e states a
    if ready.isEmpty then [] else
      (obsOf e ready a).foldl (meetReport e a ac) [ready]

private theorem mem_meet_ceiling (e : Enumeration S A O) (C D : List S)
    (a : A) (o : O) (s : S) :
    s ∈ meetCandidate e a o C D ↔
    s ∈ C ∧ ∀ t, (o, t) ∈ e.successors s a → t ∈ D := by
  simp only [meetCandidate, List.mem_filter, List.all_eq_true]
  constructor
  · rintro ⟨hc, hall⟩
    refine ⟨hc, ?_⟩
    intro t ht
    have h := hall (o, t) ht
    simpa using h
  · rintro ⟨hc, hall⟩
    refine ⟨hc, ?_⟩
    rintro ⟨r, t⟩ ht
    by_cases h : r = o
    · subst r
      simp [hall t ht]
    · simp [h]

private theorem meetReport_dom (e : Enumeration S A O) (states B : List S) (a : A)
    (ac ceilings : List (List S)) (o : O) (nonempty : B ≠ [])
    (bounded : B ⊆ states)
    (closed : ∀ s ∈ states, ∀ p ∈ e.successors s a, p.2 ∈ states) :
    dominatedBy (meetReport e a ac ceilings o) B = true ↔
      dominatedBy ceilings B = true ∧
        ∃ D ∈ ac, postList e states B a o ⊆ D := by
  rw [meetReport_eq, pruneMax_dom _ _ nonempty]
  simp only [dominatedBy_iff, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨K, ⟨C, hC, D, hD, rfl⟩, hK⟩
    refine ⟨⟨C, hC, ?_⟩, D, hD, ?_⟩
    · intro s hs
      exact (mem_meet_ceiling e C D a o s).mp (hK hs) |>.1
    · intro t ht
      obtain ⟨_, s, hs, he⟩ := mem_postList.mp ht
      exact (mem_meet_ceiling e C D a o s).mp (hK hs) |>.2 t he
  · rintro ⟨⟨C, hC, hBC⟩, D, hD, hpost⟩
    refine ⟨_, ⟨C, hC, D, hD, rfl⟩, ?_⟩
    intro s hs
    refine (mem_meet_ceiling e C D a o s).mpr ⟨hBC hs, ?_⟩
    intro t ht
    exact hpost (mem_postList.mpr ⟨closed s (bounded hs) (o, t) ht, s, hs, ht⟩)

private theorem fold_dom (e : Enumeration S A O) (states B : List S) (a : A)
    (ac ceilings : List (List S)) (os : List O) (nonempty : B ≠ [])
    (bounded : B ⊆ states)
    (closed : ∀ s ∈ states, ∀ p ∈ e.successors s a, p.2 ∈ states) :
    dominatedBy (os.foldl (meetReport e a ac) ceilings) B = true ↔
      dominatedBy ceilings B = true ∧
        ∀ o ∈ os, ∃ D ∈ ac, postList e states B a o ⊆ D := by
  induction os generalizing ceilings with
  | nil => simp
  | cons o os ih =>
    rw [List.foldl_cons, ih, meetReport_dom e states B a ac ceilings o nonempty bounded closed]
    constructor
    · rintro ⟨⟨hc, ho⟩, hs⟩
      refine ⟨hc, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ho
      · exact hs r hr
    · rintro ⟨hc, hs⟩
      exact ⟨⟨hc, hs o (List.mem_cons_self)⟩,
        fun r hr => hs r (List.mem_cons_of_mem _ hr)⟩

private theorem meetReport_valid (e : Enumeration S A O) (states : List S) (a : A)
    (ac ceilings : List (List S)) (o : O)
    (valid : ∀ C ∈ ceilings, C ∈ allNonemptyBeliefs states) :
    ∀ C ∈ meetReport e a ac ceilings o, C ∈ allNonemptyBeliefs states := by
  rw [meetReport_eq]
  intro C hC
  have hn := pruneMax_nonempty _ C hC
  have hm := pruneMax_subset _ hC
  simp only [List.mem_flatMap, List.mem_map] at hm
  obtain ⟨E, hE, D, _, rfl⟩ := hm
  exact mem_allNonemptyBeliefs.mpr
    ⟨canonical_of_filter (mem_allNonemptyBeliefs.mp (valid E hE)).1 _, hn⟩

private theorem fold_valid (e : Enumeration S A O) (states : List S) (a : A)
    (ac : List (List S)) (os : List O) (ceilings : List (List S))
    (valid : ∀ C ∈ ceilings, C ∈ allNonemptyBeliefs states) :
    ∀ C ∈ os.foldl (meetReport e a ac) ceilings,
      C ∈ allNonemptyBeliefs states := by
  induction os generalizing ceilings with
  | nil => exact valid
  | cons o os ih =>
    exact ih _ (meetReport_valid e states a ac ceilings o valid)

theorem cpre_valid (e : Enumeration S A O) (states : List S) (a : A)
    (ac : List (List S)) :
    ∀ C ∈ cpre e states a ac, C ∈ allNonemptyBeliefs states := by
  unfold cpre
  split
  · simp
  · dsimp only
    split
    · simp
    · rename_i h
      apply fold_valid
      intro C hC
      simp only [List.mem_singleton] at hC
      subst C
      exact mem_allNonemptyBeliefs.mpr
        ⟨canonical_of_filter (canonical_self states) _, List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr h)⟩

theorem cpre_iff (e : Enumeration S A O) (states B : List S) (a : A)
    (ac : List (List S)) (valid : B ∈ allNonemptyBeliefs states)
    (closed : ∀ s ∈ states, ∀ p ∈ e.successors s a, p.2 ∈ states) :
    dominatedBy (cpre e states a ac) B = true ↔
      (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
      ∀ o, postList e states B a o ≠ [] →
        dominatedBy ac (postList e states B a o) = true := by
  have nonempty := (mem_allNonemptyBeliefs.mp valid).2
  have bounded : B ⊆ states := by
    intro s hs
    exact (mem_canon.mp ((mem_allNonemptyBeliefs.mp valid).1.symm ▸ hs)).1
  have ready_iff : B ⊆ readyStates e states a ↔
      ∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true := by
    constructor
    · intro h s hs
      exact (List.mem_filter.mp (h hs)).2
    · intro h s hs
      exact List.mem_filter.mpr ⟨bounded hs, h s hs⟩
  have alive (ready : ∀ s ∈ B,
      readyTest (e.permitted s a) (e.successors s a) = true) :
      ∃ o, postList e states B a o ≠ [] := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ nonempty
    have hr := ready s hs
    simp only [readyTest, Bool.and_eq_true] at hr
    have hr' : (e.successors s a).any (fun _ => true) = true := hr.2
    obtain ⟨⟨o, t⟩, he, _⟩ := List.any_eq_true.mp hr'
    exact ⟨o, List.ne_nil_of_mem
      (mem_postList.mpr ⟨closed s (bounded hs) (o, t) he, s, hs, he⟩)⟩
  by_cases hac : ac = []
  · subst ac
    simp only [cpre, List.isEmpty_nil, ↓reduceIte, dominatedBy,
      List.any_nil, Bool.false_eq_true, false_iff]
    rintro ⟨ready, post⟩
    obtain ⟨o, hn⟩ := alive ready
    have h := post o hn
    simp at h
  · by_cases hr : readyStates e states a = []
    · have notready : ¬ (∀ s ∈ B,
          readyTest (e.permitted s a) (e.successors s a) = true) := by
        intro h
        have sub := ready_iff.mpr h
        rw [hr] at sub
        exact nonempty (List.subset_nil.mp sub)
      simp [cpre, hr, dominatedBy, notready]
    · simp only [cpre, List.isEmpty_eq_false_iff.mpr hac, List.isEmpty_eq_false_iff.mpr hr,
        Bool.false_eq_true, ↓reduceIte]
      rw [fold_dom e states B a ac [readyStates e states a] _ nonempty bounded closed]
      have single : dominatedBy [readyStates e states a] B = true ↔
          B ⊆ readyStates e states a := by
        simp [dominatedBy_iff]
      rw [single, ready_iff]
      constructor
      · rintro ⟨ready, reports⟩
        refine ⟨ready, ?_⟩
        intro o hn
        obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨_, s, hs, he⟩ := mem_postList.mp ht
        have ho : o ∈ obsOf e (readyStates e states a) a :=
          mem_obsOf.mpr ⟨s, ready_iff.mpr ready hs, t, he⟩
        exact dominatedBy_iff.mpr (reports o ho)
      · rintro ⟨ready, posts⟩
        refine ⟨ready, ?_⟩
        intro o ho
        by_cases hn : postList e states B a o = []
        · obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil _ hac
          exact ⟨D, hD, by simp [hn]⟩
        · exact dominatedBy_iff.mp (posts o hn)

end SourceOracle.Synthesis.Antichain
