import Synthesis

namespace SourceOracle.Synthesis.Antichain

variable {S : Type*} [DecidableEq S]

def dominatedBy (ac : List (List S)) (B : List S) : Bool :=
  ac.any fun C => B.all fun s => decide (s ∈ C)

theorem dominatedBy_iff {ac : List (List S)} {B : List S} :
    dominatedBy ac B = true ↔ ∃ C ∈ ac, B ⊆ C := by
  simp [dominatedBy, List.subset_def]

def insertMax (B : List S) (ac : List (List S)) : List (List S) :=
  if B = [] ∨ dominatedBy ac B then ac
  else B :: ac.filter (fun C => !dominatedBy [B] C)

theorem insertMax_subset (B : List S) (ac : List (List S)) :
    insertMax B ac ⊆ B :: ac := by
  intro C h
  unfold insertMax at h
  split at h
  · exact List.mem_cons_of_mem _ h
  · simp only [List.mem_cons, List.mem_filter] at h ⊢
    exact h.elim Or.inl (fun h => Or.inr h.1)

theorem insertMax_dom (B : List S) (ac : List (List S)) {D : List S}
    (hD : D ≠ []) :
    dominatedBy (insertMax B ac) D = true ↔ dominatedBy (B :: ac) D = true := by
  simp only [dominatedBy_iff]
  unfold insertMax
  split
  · rename_i h
    constructor
    · rintro ⟨C, hC, hDC⟩
      exact ⟨C, List.mem_cons_of_mem _ hC, hDC⟩
    · rintro ⟨C, hC, hDC⟩
      rcases List.mem_cons.mp hC with heq | hC
      · subst C
        rcases h with hB | hB
        · subst B
          exact False.elim (hD (List.subset_nil.mp hDC))
        · obtain ⟨E, hE, hBE⟩ := dominatedBy_iff.mp hB
          exact ⟨E, hE, List.Subset.trans hDC hBE⟩
      · exact ⟨C, hC, hDC⟩
  · constructor
    · rintro ⟨C, hC, hDC⟩
      simp only [List.mem_cons, List.mem_filter] at hC
      rcases hC with heq | ⟨hC, _⟩
      · subst C
        exact ⟨B, List.mem_cons_self, hDC⟩
      · exact ⟨C, List.mem_cons_of_mem _ hC, hDC⟩
    · rintro ⟨C, hC, hDC⟩
      rcases List.mem_cons.mp hC with heq | hC
      · subst C
        exact ⟨B, List.mem_cons_self, hDC⟩
      · by_cases hCB : C ⊆ B
        · exact ⟨B, List.mem_cons_self, List.Subset.trans hDC hCB⟩
        · refine ⟨C, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hC, ?_⟩), hDC⟩
          have hd : dominatedBy [B] C = false := by
            cases he : dominatedBy [B] C with
            | false => rfl
            | true =>
              exfalso
              apply hCB
              obtain ⟨E, hE, hCE⟩ := dominatedBy_iff.mp he
              have : E = B := by simpa using hE
              subst E
              exact hCE
          simp [hd]

def pruneMax : List (List S) → List (List S)
  | [] => []
  | B :: ac => insertMax B (pruneMax ac)

theorem pruneMax_dom (ac : List (List S)) (B : List S) (hB : B ≠ []) :
    dominatedBy (pruneMax ac) B = true ↔ dominatedBy ac B = true := by
  induction ac with
  | nil => rfl
  | cons C ac ih =>
    rw [pruneMax, insertMax_dom C (pruneMax ac) hB]
    simp only [dominatedBy_iff, List.mem_cons]
    constructor <;> rintro ⟨D, hD, hBD⟩
    · rcases hD with heq | hD
      · subst D
        exact ⟨C, Or.inl rfl, hBD⟩
      · have h := (dominatedBy_iff.mpr ⟨D, hD, hBD⟩)
        obtain ⟨E, hE, hBE⟩ := dominatedBy_iff.mp (ih.mp h)
        exact ⟨E, Or.inr hE, hBE⟩
    · rcases hD with heq | hD
      · subst D
        exact ⟨C, Or.inl rfl, hBD⟩
      · have h := (dominatedBy_iff.mpr ⟨D, hD, hBD⟩)
        obtain ⟨E, hE, hBE⟩ := dominatedBy_iff.mp (ih.mpr h)
        exact ⟨E, Or.inr hE, hBE⟩

theorem pruneMax_subset (ac : List (List S)) : pruneMax ac ⊆ ac := by
  induction ac with
  | nil => exact List.Subset.refl _
  | cons B ac ih =>
    intro C h
    rcases List.mem_cons.mp (insertMax_subset B (pruneMax ac) h) with rfl | hC
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hC)

theorem insertMax_nonempty (B : List S) (ac : List (List S))
    (h : ∀ C ∈ ac, C ≠ []) : ∀ C ∈ insertMax B ac, C ≠ [] := by
  intro C hC
  unfold insertMax at hC
  split at hC
  · exact h C hC
  · rename_i hn
    simp only [List.mem_cons, List.mem_filter] at hC
    rcases hC with rfl | ⟨hC, _⟩
    · exact fun he => hn (Or.inl he)
    · exact h C hC

theorem pruneMax_nonempty (ac : List (List S)) :
    ∀ C ∈ pruneMax ac, C ≠ [] := by
  induction ac with
  | nil => simp [pruneMax]
  | cons B ac ih => exact insertMax_nonempty B (pruneMax ac) ih

theorem insertMax_pairwise (B : List S) (ac : List (List S))
    (h : ac.Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B)) :
    (insertMax B ac).Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B) := by
  unfold insertMax
  split
  · exact h
  · rename_i hn
    apply List.Pairwise.cons
    · intro C hC
      have hm := List.mem_filter.mp hC
      constructor
      · intro hBC
        apply hn
        exact Or.inr (dominatedBy_iff.mpr ⟨C, hm.1, hBC⟩)
      · intro hCB
        have hd : dominatedBy [B] C = true := dominatedBy_iff.mpr ⟨B, by simp, hCB⟩
        simp [hd] at hm
    · exact h.filter _

theorem pruneMax_pairwise (ac : List (List S)) :
    (pruneMax ac).Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B) := by
  induction ac with
  | nil => exact List.Pairwise.nil
  | cons B ac ih => exact insertMax_pairwise B (pruneMax ac) ih

theorem canonical_self (states : List S) : canon states states = states := by
  simp [canon]

theorem canonical_of_filter {states B : List S} (hc : canon states B = B)
    (p : S → Bool) : canon states (B.filter p) = B.filter p := by
  calc
    canon states (B.filter p) = (canon states B).filter p := by
      simp [canon, List.filter_filter, Bool.and_comm]
    _ = B.filter p := by rw [hc]

end SourceOracle.Synthesis.Antichain
