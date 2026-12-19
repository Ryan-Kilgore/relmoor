import SynthesisComplete

namespace SourceOracle.Synthesis
open scoped List

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]

private theorem erase_other {x a : S} (ne : x ≠ a) :
    ∀ {ys : List S}, x ∈ ys → x ∈ ys.erase a := by
  intro ys h
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    rw [List.erase_cons]
    by_cases eq : y = a
    · subst y
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with h | h
      · exact False.elim (ne h)
      · exact h
    · have be : (y == a) = false := beq_eq_false_iff_ne.mpr eq
      simp only [be, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)

private theorem erase_length {a : S} :
    ∀ {ys : List S}, a ∈ ys → (ys.erase a).length + 1 = ys.length := by
  intro ys h
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    rw [List.erase_cons]
    by_cases eq : y = a
    · subst y
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
    · have be : (y == a) = false := beq_eq_false_iff_ne.mpr eq
      simp only [be, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with h | h
      · exact False.elim (eq h.symm)
      · exact congrArg Nat.succ (ih h)

private theorem nodup_subset_length {xs ys : List S}
    (nod : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at nod
    have ha : a ∈ ys := sub (List.mem_cons_self ..)
    have hs : t ⊆ ys.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => nod.1 (h ▸ hx)
      exact erase_other hxa (sub (List.mem_cons_of_mem _ hx))
    calc t.length + 1 ≤ (ys.erase a).length + 1 := Nat.succ_le_succ (ih nod.2 hs)
      _ = ys.length := erase_length ha

/-- Only sizes 1 through min(b,n) are generated, rather than the powerset. -/
def smallBeliefs (states : List S) (b : Nat) : List (List S) :=
  ((List.range (min b states.length)).flatMap fun k =>
    (states.sublistsLen (k + 1)).map (canon states)).filter (! ·.isEmpty)

/-- Candidate visits are bounded by the sum of binomial coefficients through min(b,n).
This bounds candidates, not row processing or equality-comparison costs. -/
theorem smallBeliefs_length_le (states : List S) (b : Nat) :
    (smallBeliefs states b).length ≤
      ((List.range (min b states.length)).map fun k => Nat.choose states.length (k + 1)).sum := by
  have h := (List.filter_sublist (p := fun B : List S => ! B.isEmpty)
    (l := (List.range (min b states.length)).flatMap fun k =>
      (states.sublistsLen (k + 1)).map (canon states))).length_le
  simpa [smallBeliefs, List.length_flatMap, List.length_sublistsLen] using h

def reports (e : Enumeration S A O) (B : List S) (a : A) : List O :=
  (B.flatMap fun s => (e.successors s a).map Prod.fst).eraseDups

/-- Distinct targets for a report, including targets outside the listed states. -/
def cellTargets (e : Enumeration S A O) (states : List S) (a : A) (o : O) : List S :=
  (((states.flatMap fun s => e.successors s a).filter fun p => p.1 == o).map Prod.snd).eraseDups

theorem mem_cellTargets {e : Enumeration S A O} {states : List S} {a o t} :
    t ∈ cellTargets e states a o ↔ ∃ s ∈ states, (o,t) ∈ e.successors s a := by
  simp only [cellTargets, List.mem_eraseDups, List.mem_map, List.mem_filter,
    List.mem_flatMap, beq_iff_eq]
  constructor
  · rintro ⟨⟨r,u⟩, ⟨⟨s, hs, he⟩, hr⟩, hu⟩
    change r = o at hr
    change u = t at hu
    subst r u
    exact ⟨s, hs, he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨(o,t), ⟨⟨s, hs, he⟩, rfl⟩, rfl⟩

theorem cellTargets_report {e : Enumeration S A O} {states : List S} {a o}
    (h : cellTargets e states a o ≠ []) : o ∈ reports e states a := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨s, hs, he⟩ := mem_cellTargets.mp ht
  simp only [reports, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact ⟨s, hs, (o,t), he, rfl⟩

theorem post_subset {e : Enumeration S A O} {states B C : List S} {a o}
    (h : B ⊆ C) : postList e states B a o ⊆ postList e states C a o := by
  intro t ht
  obtain ⟨hs, s, hb, he⟩ := mem_postList.mp ht
  exact mem_postList.mpr ⟨hs, s, h hb, he⟩

theorem post_nodup (e : Enumeration S A O) {states : List S} (h : states.Nodup)
    (B : List S) (a : A) (o : O) : (postList e states B a o).Nodup := by
  exact h.sublist (by unfold postList; exact List.filter_sublist)

theorem post_report {e : Enumeration S A O} {states B : List S} {a o}
    (h : postList e states B a o ≠ []) : o ∈ reports e B a := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨_, s, hs, edge⟩ := mem_postList.mp ht
  simp only [reports, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact ⟨s, hs, (o,t), edge, rfl⟩

/-- The observation-cell bound counts distinct target states, not rows. -/
def obsCellBound (e : Enumeration S A O) (states : List S) (cmds : List A) (b : Nat) : Bool :=
  cmds.all fun a => (reports e states a).all fun o => decide ((cellTargets e states a o).length ≤ b)

theorem obsCellBound_iff {e : Enumeration S A O} {states : List S} {cmds : List A} {b : Nat} :
    obsCellBound e states cmds b = true ↔
      ∀ a ∈ cmds, ∀ o, (cellTargets e states a o).length ≤ b := by
  simp only [obsCellBound, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h a ha o
    by_cases hn : cellTargets e states a o = []
    · simp [hn]
    · exact h a ha o (cellTargets_report hn)
  · intro h a ha o _
    exact h a ha o

private theorem eraseDups_nodup (xs : List S) : xs.eraseDups.Nodup := by
  have aux (n : Nat) (ys : List S) (bound : ys.length ≤ n) : ys.eraseDups.Nodup := by
    induction n generalizing ys with
    | zero => have h := List.length_eq_zero_iff.mp (Nat.le_zero.mp bound); subst ys; exact List.nodup_nil
    | succ n ih =>
      cases ys with
      | nil => exact List.nodup_nil
      | cons y ys =>
        rw [List.eraseDups_cons, List.nodup_cons]
        refine ⟨?_, ih _ (List.length_filter_le .. |>.trans (Nat.le_of_succ_le_succ bound))⟩
        intro h
        have yes := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
        simp at yes
  exact aux xs.length xs (Nat.le_refl _)

/-- Indexed observation cells are a second table view. Its provenance must
establish exact, duplicate-free target lists and coverage of occurring cells. -/
def GroupsCorrespond (e : Enumeration S A O) (states : List S) (cmds : List A)
    (groups : A → List (O × List S)) : Prop :=
  ∀ a ∈ cmds,
    (∀ o L, (o,L) ∈ groups a → L.Nodup ∧ ∀ t, t ∈ L ↔ ∃ s ∈ states, (o,t) ∈ e.successors s a) ∧
    ∀ o ∈ reports e states a, ∃ L, (o,L) ∈ groups a

/-- Linear in the grouped presentation (one visit per bucket and target);
does not construct or verify the supplied index from raw equality-only rows. -/
def groupedObsCellBound (cmds : List A) (groups : A → List (O × List S)) (b : Nat) : Bool :=
  cmds.all fun a => (groups a).all fun row => decide (row.2.length ≤ b)

theorem groupedObsCellBound_iff {e : Enumeration S A O} {states : List S} {cmds : List A}
    {groups : A → List (O × List S)} (h : GroupsCorrespond e states cmds groups) (b : Nat) :
    groupedObsCellBound cmds groups b = true ↔ obsCellBound e states cmds b = true := by
  have size {a o L} (ha : a ∈ cmds) (hl : (o,L) ∈ groups a) :
      L.length = (cellTargets e states a o).length := by
    obtain ⟨nd,mem⟩ := (h a ha).1 o L hl
    have same (t : S) : t ∈ L ↔ t ∈ cellTargets e states a o := (mem t).trans mem_cellTargets.symm
    exact Nat.le_antisymm (nodup_subset_length nd (fun t => (same t).mp))
      (nodup_subset_length (eraseDups_nodup _) (fun t => (same t).mpr))
  simp only [groupedObsCellBound, obsCellBound, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro yes a ha o ho
    obtain ⟨L,hL⟩ := (h a ha).2 o ho
    exact size ha hL ▸ yes a ha (o,L) hL
  · intro yes a ha
    rintro ⟨o,L⟩ hL
    rw [size ha hL]
    exact (obsCellBound_iff.mp (by simpa [obsCellBound, List.all_eq_true] using yes)) a ha o

theorem obsCellBound_post {e : Enumeration S A O} {states B : List S} {cmds : List A} {b : Nat}
    (nodup : states.Nodup) (bound : obsCellBound e states cmds b = true)
    (subset : B ⊆ states) {a} (ha : a ∈ cmds) (o : O) :
    (postList e states B a o).length ≤ b := by
  have sub : postList e states states a o ⊆ cellTargets e states a o := by
    intro t ht
    obtain ⟨_, s, hs, he⟩ := mem_postList.mp ht
    exact mem_cellTargets.mpr ⟨s, hs, he⟩
  exact (nodup_subset_length (post_nodup e nodup B a o)
    (fun _ ht => sub (post_subset subset ht))).trans ((obsCellBound_iff.mp bound) a ha o)

theorem mem_smallBeliefs {states B : List S} {b : Nat} (nd : states.Nodup) :
    B ∈ smallBeliefs states b ↔ canon states B = B ∧ B ≠ [] ∧ B.length ≤ b := by
  simp only [smallBeliefs, List.mem_filter, List.mem_flatMap, List.mem_range,
    List.mem_map, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨k, hk, C, hc, rfl⟩, hn⟩
    have hc' := List.mem_sublistsLen.mp hc
    refine ⟨canon_idem .., hn, ?_⟩
    have sub : canon states C ⊆ C := fun s hs => (mem_canon.mp hs).2
    have nod : (canon states C).Nodup := nd.sublist List.filter_sublist
    exact (nodup_subset_length nod sub).trans (hc'.2 ▸ Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hk (Nat.min_le_left ..)))
  · rintro ⟨canonical, live, size⟩
    have sub : B <+ states := by rw [← canonical]; exact List.filter_sublist
    have pos : 0 < B.length := List.length_pos_iff.mpr live
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    refine ⟨⟨k, ?_, B, ?_, canonical⟩, live⟩
    · apply Nat.lt_min.mpr
      exact ⟨Nat.lt_of_succ_le (hk ▸ size), Nat.lt_of_succ_le (hk ▸ sub.length_le)⟩
    · exact List.mem_sublistsLen.mpr ⟨sub, hk⟩

/-- Size preservation is checked for every supplied command, not only viable moves. -/
def sizePreserving (e : Enumeration S A O) (states : List S) (cmds : List A) (b : Nat) : Bool :=
  (smallBeliefs states b).all fun B => cmds.all fun a =>
    (reports e B a).all fun o => decide ((postList e states B a o).length ≤ b)

theorem sizePreserving_iff {e : Enumeration S A O} {states : List S} {cmds : List A} {b : Nat}
    (nd : states.Nodup) : sizePreserving e states cmds b = true ↔
      ∀ B, canon states B = B → B ≠ [] → B.length ≤ b →
        ∀ a ∈ cmds, ∀ o, (postList e states B a o).length ≤ b := by
  simp only [sizePreserving, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h B hc hn hs a ha o
    by_cases hp : postList e states B a o = []
    · simp [hp]
    · exact h B (mem_smallBeliefs nd |>.mpr ⟨hc, hn, hs⟩) a ha o (post_report hp)
  · intro h B hB a ha o _
    obtain ⟨hc, hn, hs⟩ := (mem_smallBeliefs nd).mp hB
    exact h B hc hn hs a ha o

theorem obsCellBound_implies_sizePreserving {e : Enumeration S A O} {states : List S}
    {cmds : List A} {b : Nat} (nd : states.Nodup) (h : obsCellBound e states cmds b = true) :
    sizePreserving e states cmds b = true := by
  apply (sizePreserving_iff nd).mpr
  intro B hc _ _ a ha o
  have sub : B ⊆ states := by rw [← hc]; exact List.filter_sublist.subset
  exact obsCellBound_post nd h sub ha o

def boundedWin (e : Enumeration S A O) (states : List S) (cmds : List A) (b : Nat) : List (List S) :=
  let init := smallBeliefs states b
  gfpIter (fun W B => cmds.any (moveOK e states W B)) init.length init

theorem boundedWin_sublist (e : Enumeration S A O) (states : List S) (cmds : List A) (b : Nat) :
    boundedWin e states cmds b <+ smallBeliefs states b := gfpIter_sublist ..

theorem boundedWin_moves {e : Enumeration S A O} {states : List S} {cmds : List A} {b : Nat} {B}
    (h : B ∈ boundedWin e states cmds b) :
    ∃ a ∈ cmds, moveOK e states (boundedWin e states cmds b) B a = true := by
  have fix := gfpIter_fix (fun W B => cmds.any (moveOK e states W B))
    (smallBeliefs states b) _ (Nat.le_refl _)
  change gfpStep _ (boundedWin e states cmds b) = boundedWin e states cmds b at fix
  rw [← fix] at h
  exact List.any_eq_true.mp (List.mem_filter.mp h).2

theorem boundedWin_subset_win {e : Enumeration S A O} {states : List S} {cmds : List A} {b : Nat}
    (nd : states.Nodup) : boundedWin e states cmds b ⊆ win e states cmds := by
  apply win_contains (· ∈ boundedWin e states cmds b)
  · intro B h
    obtain ⟨hc, hn, _⟩ := (mem_smallBeliefs (b := b) nd).mp ((boundedWin_sublist e states cmds b).subset h)
    exact mem_allNonemptyBeliefs.mpr ⟨hc, hn⟩
  · intro B h
    obtain ⟨a, ha, hm⟩ := boundedWin_moves h
    exact ⟨a, ha, moveOK_iff.mp hm⟩

theorem boundedWin_complete {e : Enumeration S A O} {states : List S} {cmds : List A} {b : Nat}
    (nd : states.Nodup) (preserve : sizePreserving e states cmds b = true) {B : List S}
    (hwin : B ∈ win e states cmds) (size : B.length ≤ b) : B ∈ boundedWin e states cmds b := by
  let P := fun B : List S => B ∈ win e states cmds ∧ B.length ≤ b
  have base : ∀ B, P B → B ∈ smallBeliefs states b := by
    intro B ⟨hw, hs⟩
    obtain ⟨hc, hn⟩ := mem_allNonemptyBeliefs.mp ((win_sublist e states cmds).subset hw)
    exact (mem_smallBeliefs nd).mpr ⟨hc, hn, hs⟩
  have inv : ∀ W, (∀ B, P B → B ∈ W) → ∀ B, P B → B ∈ gfpStep (fun W B => cmds.any (moveOK e states W B)) W := by
    intro W ih B hB
    obtain ⟨a, ha, hm⟩ := win_moves hB.1
    obtain ⟨ready, post⟩ := moveOK_iff.mp hm
    obtain ⟨hc, hn⟩ := mem_allNonemptyBeliefs.mp ((win_sublist e states cmds).subset hB.1)
    refine List.mem_filter.mpr ⟨ih B hB, List.any_eq_true.mpr ⟨a, ha, moveOK_iff.mpr ⟨ready, ?_⟩⟩⟩
    intro o live
    exact ih _ ⟨post o live, (sizePreserving_iff nd).mp preserve B hc hn hB.2 a ha o⟩
  exact gfpIter_invariant _ (fun W => ∀ B, P B → B ∈ W) inv _ _ base B ⟨hwin, size⟩

theorem boundedWin_iff {e : Enumeration S A O} {states B : List S} {cmds : List A} {b : Nat}
    (nd : states.Nodup) (preserve : sizePreserving e states cmds b = true) (size : B.length ≤ b) :
    B ∈ boundedWin e states cmds b ↔ B ∈ win e states cmds :=
  ⟨fun h => boundedWin_subset_win nd h, fun h => boundedWin_complete nd preserve h size⟩

theorem initial_one_step_sound {e : Enumeration S A O} {states B : List S}
    {cmds : List A} {b : Nat} (nd : states.Nodup)
    (canonical : canon states B = B) (live : B ≠ [])
    (h : ∃ a ∈ cmds, moveOK e states (boundedWin e states cmds b) B a = true) :
    B ∈ win e states cmds := by
  obtain ⟨a, ha, hm⟩ := h
  obtain ⟨ready, post⟩ := moveOK_iff.mp hm
  let P := fun D : List S => D = B ∨ D ∈ win e states cmds
  apply win_contains P
  · intro D hD
    rcases hD with rfl | hD
    · exact mem_allNonemptyBeliefs.mpr ⟨canonical, live⟩
    · exact (win_sublist e states cmds).subset hD
  · intro D hD
    rcases hD with rfl | hD
    · exact ⟨a, ha, ready, fun o hn => Or.inr (boundedWin_subset_win nd (post o hn))⟩
    · obtain ⟨a, ha, hm⟩ := win_moves hD
      obtain ⟨ready, post⟩ := moveOK_iff.mp hm
      exact ⟨a, ha, ready, fun o hn => Or.inr (post o hn)⟩
  · exact Or.inl rfl

/-- Even an oversized canonical initial belief is decided by one step into the
bounded fixed point when every observation cell is bounded. -/
theorem initial_one_step_iff {e : Enumeration S A O} {states B : List S}
    {cmds : List A} {b : Nat} (nd : states.Nodup)
    (bound : obsCellBound e states cmds b = true)
    (canonical : canon states B = B) (live : B ≠ []) :
    B ∈ win e states cmds ↔
      ∃ a ∈ cmds, moveOK e states (boundedWin e states cmds b) B a = true := by
  have subset : B ⊆ states := by rw [← canonical]; exact List.filter_sublist.subset
  constructor
  · intro h
    obtain ⟨a, ha, hm⟩ := win_moves h
    obtain ⟨ready, post⟩ := moveOK_iff.mp hm
    refine ⟨a, ha, moveOK_iff.mpr ⟨ready, ?_⟩⟩
    intro o hn
    exact boundedWin_complete nd (obsCellBound_implies_sizePreserving nd bound)
      (post o hn) (obsCellBound_post nd bound subset ha o)
  · exact initial_one_step_sound nd canonical live

end SourceOracle.Synthesis
