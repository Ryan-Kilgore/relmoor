import Synthesis

namespace SourceOracle.Synthesis
open Core3 (Moore)

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]
variable {e : Enumeration S A O} {states : List S} {cmds : List A}

/-- Every postfixed predicate on nonempty canonical beliefs survives the filter.
The predicate need not be decidable: only the executable filter is. -/
theorem win_contains (P : List S → Prop)
    (base : ∀ B, P B → B ∈ allNonemptyBeliefs states)
    (step : ∀ B, P B → ∃ a ∈ cmds,
      (∀ s ∈ B, readyTest (e.permitted s a) (e.successors s a) = true) ∧
      ∀ o, postList e states B a o ≠ [] → P (postList e states B a o)) :
    ∀ B, P B → B ∈ win e states cmds := by
  apply gfpIter_invariant (fun W B => cmds.any (moveOK e states W B))
    (fun W => ∀ B, P B → B ∈ W) _ _ _ base
  intro W ih B hB
  obtain ⟨a, ha, ready, post⟩ := step B hB
  exact List.mem_filter.mpr ⟨ih B hB, List.any_eq_true.mpr
    ⟨a, ha, moveOK_iff.mpr ⟨ready, fun o hn => ih _ (post o hn)⟩⟩⟩

/-- No assumptions on the controller's memory type, equality, or effectiveness. -/
theorem win_of_safe {src : Source S A O} (exactRows : Corresponds src e)
    (_closed : ClosedStates e states cmds) {M : Type*} (ctl : Moore A O M)
    (menu : ∀ m, ctl.move m ∈ cmds) (m0 : M) {initial : List S}
    (live : initial ≠ []) (covers : initial ⊆ states)
    (safe : ∀ s ∈ initial, ∀ n, Safe src ctl n s m0) :
    canon states initial ∈ win e states cmds := by
  let P := fun B => B ∈ allNonemptyBeliefs states ∧ ∃ m, ∀ s ∈ B, ∀ n, Safe src ctl n s m
  apply win_contains P (fun _ h => h.1)
  · rintro B ⟨hB, m, hs⟩
    refine ⟨ctl.move m, menu m, fun s hm => (readyTest_iff exactRows _ _).mpr
      (hs s hm 0 s m (.here 0 s m)), ?_⟩
    intro o hn
    refine ⟨mem_allNonemptyBeliefs.mpr ⟨canon_idem .., hn⟩, ctl.update m o, ?_⟩
    intro t ht n z q path
    obtain ⟨_, s, hm, edge⟩ := mem_postList.mp ht
    exact hs s hm (n+1) z q (.next ((exactRows.1 ..).mp edge) path)
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ live
    have present : s ∈ canon states initial := mem_canon.mpr ⟨covers hs, hs⟩
    exact ⟨mem_allNonemptyBeliefs.mpr ⟨canon_idem .., List.ne_nil_of_mem present⟩,
      m0, fun s hs => safe s (mem_canon.mp hs).2⟩

theorem synthesize_complete {src : Source S A O} (exactRows : Corresponds src e)
    (closed : ClosedStates e states cmds) {M : Type*} (ctl : Moore A O M)
    (menu : ∀ m, ctl.move m ∈ cmds) (m0 : M) {initial : List S}
    (live : initial ≠ []) (covers : initial ⊆ states)
    (safe : ∀ s ∈ initial, ∀ n, Safe src ctl n s m0) :
    ∃ r, synthesize e states cmds initial = some r :=
  synthesize_some_iff.mpr (win_of_safe exactRows closed ctl menu m0 live covers safe)

end SourceOracle.Synthesis
