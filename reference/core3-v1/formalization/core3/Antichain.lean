import AntichainPre
import SynthesisClosed

namespace SourceOracle.Synthesis.Antichain

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]
variable {e : Enumeration S A O} {states : List S} {cmds : List A}

/-- Compare downsets by checking only the ceilings of the left operand. -/
def coveredBy (left right : List (List S)) : Bool := left.all (dominatedBy right)

def step (e : Enumeration S A O) (states : List S) (cmds : List A)
    (ac : List (List S)) : List (List S) :=
  pruneMax (cmds.flatMap fun a => cpre e states a ac)

/-- Fuel is consumed only on a strict change of the represented downset.
Neither the powerset nor its cardinality after each pass is computed. -/
def iterate (next : List (List S) → List (List S)) : Nat → List (List S) → List (List S)
  | 0, ac => ac
  | fuel + 1, ac =>
    let nextAC := next ac
    if coveredBy ac nextAC then ac else iterate next fuel nextAC

def winning (e : Enumeration S A O) (states : List S) (cmds : List A) : List (List S) :=
  iterate (step e states cmds) (2 ^ states.dedup.length) (pruneMax [states])

private def Valid (states : List S) (ac : List (List S)) : Prop :=
  ∀ B ∈ ac, B ∈ allNonemptyBeliefs states

private def LeFamily (states : List S) (left right : List (List S)) : Prop :=
  ∀ B ∈ allNonemptyBeliefs states, dominatedBy left B = true → dominatedBy right B = true

private theorem covered_sem {left right : List (List S)} (ok : Valid states left) :
    coveredBy left right = true ↔ LeFamily states left right := by
  rw [coveredBy, List.all_eq_true]
  constructor
  · intro h B _ hb
    obtain ⟨C, hc, bc⟩ := dominatedBy_iff.mp hb
    obtain ⟨D, hd, cd⟩ := dominatedBy_iff.mp (h C hc)
    exact dominatedBy_iff.mpr ⟨D, hd, List.Subset.trans bc cd⟩
  · intro h B hb
    exact h B (ok B hb) (dominatedBy_iff.mpr ⟨B,hb,List.Subset.refl _⟩)

private theorem step_valid (ac : List (List S)) : Valid states (step e states cmds ac) := by
  intro B hb
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp (pruneMax_subset _ hb)
  exact cpre_valid e states a ac B h

private theorem step_iff (closed : ClosedStates e states cmds) {ac : List (List S)}
    {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (step e states cmds ac) B = true ↔ ∃ a ∈ cmds,
      (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
      ∀ o, postList e states B a o ≠ [] → dominatedBy ac (postList e states B a o) = true := by
  rw [step, pruneMax_dom _ _ (mem_allNonemptyBeliefs.mp hB).2]
  constructor
  · intro h
    obtain ⟨C, hc, hb⟩ := dominatedBy_iff.mp h
    obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
    exact ⟨a, ha, (cpre_iff e states B a ac hB (fun s hs => closed s hs a ha)).mp
      (dominatedBy_iff.mpr ⟨C,hca,hb⟩)⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨C, hc, hb⟩ := dominatedBy_iff.mp
      ((cpre_iff e states B a ac hB (fun s hs => closed s hs a ha)).mpr h)
    exact dominatedBy_iff.mpr ⟨C,List.mem_flatMap.mpr ⟨a,ha,hc⟩,hb⟩

private theorem step_mono (closed : ClosedStates e states cmds) {lo hi : List (List S)}
    (incl : LeFamily states lo hi) : LeFamily states (step e states cmds lo) (step e states cmds hi) := by
  intro B hB h
  obtain ⟨a, ha, ready, post⟩ := (step_iff closed hB).mp h
  exact (step_iff closed hB).mpr ⟨a, ha, ready, fun o hn =>
    incl _ (mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,hn⟩) (post o hn)⟩

private def volume (states : List S) (ac : List (List S)) : Nat :=
  ((allNonemptyBeliefs states).filter (dominatedBy ac)).length

private theorem volume_lt {lo hi : List (List S)} (ok : Valid states hi)
    (incl : LeFamily states lo hi) (strict : coveredBy hi lo ≠ true) :
    volume states lo < volume states hi := by
  let U := allNonemptyBeliefs states
  have eq : (U.filter (dominatedBy hi)).filter (dominatedBy lo) = U.filter (dominatedBy lo) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro B hB
    cases h : dominatedBy lo B with
    | false => rfl
    | true => simp only [incl B hB h, Bool.and_self]
  have sub : List.Sublist (U.filter (dominatedBy lo)) (U.filter (dominatedBy hi)) :=
    eq ▸ List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro same
  have eq' := sub.eq_of_length same
  apply strict
  apply (covered_sem ok).mpr
  intro B hB h
  have hm : B ∈ U.filter (dominatedBy hi) := List.mem_filter.mpr ⟨hB,h⟩
  exact (List.mem_filter.mp (eq'.symm ▸ hm)).2

theorem top_dominates {B : List S} (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (pruneMax [states]) B = true := by
  obtain ⟨hc, hn⟩ := mem_allNonemptyBeliefs.mp hB
  apply (pruneMax_dom _ _ hn).mpr
  exact dominatedBy_iff.mpr ⟨states,List.mem_cons_self,fun _ hs => (mem_canon.mp (hc.symm ▸ hs)).1⟩

private theorem top_valid : Valid states (pruneMax [states]) := by
  intro B hb
  have eq := List.mem_singleton.mp (pruneMax_subset _ hb)
  exact mem_allNonemptyBeliefs.mpr ⟨eq ▸ canonical_self states, pruneMax_nonempty _ B hb⟩

theorem iterate_preserves {B : List S → Prop} {next : List (List S) → List (List S)}
    (closed : ∀ ac, (∀ C, B C → dominatedBy ac C = true) → ∀ C, B C → dominatedBy (next ac) C = true)
    (n : Nat) (ac : List (List S)) (h : ∀ C, B C → dominatedBy ac C = true) :
    ∀ C, B C → dominatedBy (iterate next n ac) C = true := by
  induction n generalizing ac with
  | zero => exact h
  | succ n ih =>
    simp only [iterate]
    split
    · exact h
    · exact ih _ (closed ac h)
/-- The finite descending iteration argument is independent of the predecessor
operator.  The volume used in the proof is not evaluated by the iterator. -/
private theorem iterate_postfixed (next : List (List S) → List (List S))
    (valid : ∀ ac B, B ∈ next ac → B ∈ allNonemptyBeliefs states)
    (mono : ∀ lo hi, (∀ B ∈ allNonemptyBeliefs states,
        dominatedBy lo B = true → dominatedBy hi B = true) →
      ∀ B ∈ allNonemptyBeliefs states,
        dominatedBy (next lo) B = true → dominatedBy (next hi) B = true)
    (n : Nat) (ac : List (List S))
    (ok : ∀ B ∈ ac, B ∈ allNonemptyBeliefs states)
    (desc : ∀ B ∈ allNonemptyBeliefs states,
      dominatedBy (next ac) B = true → dominatedBy ac B = true)
    (fuel : volume states ac ≤ n) :
    (∀ B ∈ iterate next n ac, B ∈ allNonemptyBeliefs states) ∧
      ∀ B ∈ allNonemptyBeliefs states, dominatedBy (iterate next n ac) B = true →
        dominatedBy (next (iterate next n ac)) B = true := by
  induction n generalizing ac with
  | zero =>
    refine ⟨ok, (covered_sem ok).mp ?_⟩
    by_cases done : coveredBy ac (next ac) = true
    · exact done
    · exact False.elim (Nat.not_lt_of_le (fuel.trans (Nat.zero_le _)) (volume_lt ok desc done))
  | succ n ih =>
    simp only [iterate]
    split
    next done => exact ⟨ok, (covered_sem ok).mp done⟩
    next done =>
      exact ih _ (valid _) (mono _ _ desc)
        (Nat.le_of_lt_succ ((volume_lt ok desc done).trans_le fuel))

/-- Descending from the top takes at most the number of canonical beliefs,
bounded by the powerset size without computing the powerset. -/
theorem iterate_top_postfixed (next : List (List S) → List (List S))
    (valid : ∀ ac B, B ∈ next ac → B ∈ allNonemptyBeliefs states)
    (mono : ∀ lo hi, LeFamily states lo hi → LeFamily states (next lo) (next hi)) :
    let final := iterate next (2 ^ states.dedup.length) (pruneMax [states])
    (∀ B ∈ final, B ∈ allNonemptyBeliefs states) ∧ LeFamily states final (next final) := by
  apply iterate_postfixed next valid mono _ _ top_valid (fun _ hB _ => top_dominates hB)
  exact (List.length_filter_le ..).trans (by
    unfold allNonemptyBeliefs
    exact (List.length_filter_le ..).trans (by rw [List.length_map, List.length_sublists]))

private theorem winning_postfixed (closed : ClosedStates e states cmds) :
    Valid states (winning e states cmds) ∧
    LeFamily states (winning e states cmds) (step e states cmds (winning e states cmds)) :=
  iterate_top_postfixed _ step_valid (fun _ _ => step_mono closed)

theorem winning_valid (closed : ClosedStates e states cmds) {B : List S}
    (h : B ∈ winning e states cmds) : B ∈ allNonemptyBeliefs states :=
  (winning_postfixed closed).1 B h

theorem winning_pairwise (e : Enumeration S A O) (states : List S) (cmds : List A) :
    (winning e states cmds).Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B) := by
  have aux (n : Nat) (ac : List (List S)) (h : ac.Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B)) :
      (iterate (step e states cmds) n ac).Pairwise (fun B C => ¬ B ⊆ C ∧ ¬ C ⊆ B) := by
    induction n generalizing ac with
    | zero => exact h
    | succ n ih =>
      simp only [iterate]
      split
      · exact h
      · exact ih _ (pruneMax_pairwise _)
  exact aux _ _ (pruneMax_pairwise _)

/-- Exact agreement, not an approximation or a bound on the allowed memory. -/
theorem winning_iff (closed : ClosedStates e states cmds) {B : List S}
    (hB : B ∈ allNonemptyBeliefs states) :
    dominatedBy (winning e states cmds) B = true ↔ B ∈ win e states cmds := by
  constructor
  · let P := fun C => C ∈ allNonemptyBeliefs states ∧ dominatedBy (winning e states cmds) C = true
    intro hd
    apply win_contains P (fun _ h => h.1) _ B ⟨hB,hd⟩
    rintro C ⟨hC, dom⟩
    obtain ⟨a, ha, ready, post⟩ := (step_iff closed hC).mp ((winning_postfixed closed).2 C hC dom)
    exact ⟨a,ha,ready,fun o hn => ⟨mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,hn⟩,post o hn⟩⟩
  · have base {C} (h : C ∈ win e states cmds) := (win_sublist e states cmds).subset h
    apply iterate_preserves (B := (· ∈ win e states cmds)) (next := step e states cmds) _ _ _
      (fun _ h => top_dominates (base h)) B
    intro ac ih C h
    obtain ⟨a,ha,ok⟩ := win_moves h
    have ⟨ready, post⟩ := moveOK_iff.mp ok
    exact (step_iff closed (base h)).mpr ⟨a,ha,ready,fun o hn => ih _ (post o hn)⟩

theorem winning_closed (closed : ClosedStates e states cmds) {B : List S}
    (h : B ∈ winning e states cmds) : ∃ a ∈ cmds,
    (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
    ∀ o, postList e states B a o ≠ [] →
      dominatedBy (winning e states cmds) (postList e states B a o) = true := by
  have valid := winning_valid closed h
  apply (step_iff closed valid).mp
  exact (winning_postfixed closed).2 _ valid (dominatedBy_iff.mpr ⟨B,h,List.Subset.refl _⟩)

end SourceOracle.Synthesis.Antichain
