import BoundedDisclosure
import AntichainSynthesize

namespace SourceOracle.Synthesis

variable {S A O : Type*} [DecidableEq S] [DecidableEq O]
variable {e : Enumeration S A O} {states initial : List S} {cmds : List A} {b : Nat}

private theorem bounded_profile (nd : states.Nodup) :
    Antichain.Profile e states cmds (boundedWin e states cmds b) := by
  constructor
  · intro B h
    exact (win_sublist e states cmds).subset (boundedWin_subset_win nd h)
  · intro B h
    obtain ⟨a, ha, hm⟩ := boundedWin_moves h
    obtain ⟨ready, post⟩ := moveOK_iff.mp hm
    exact ⟨a,ha,ready,fun o hn => Antichain.dominatedBy_iff.mpr ⟨_, post o hn, List.Subset.refl _⟩⟩

private theorem initial_dom {F : List (List S)} (cover : initial ⊆ states) :
    Antichain.dominatedBy F initial = true ↔ Antichain.dominatedBy F (canon states initial) = true := by
  simp only [Antichain.dominatedBy_iff]
  constructor
  · rintro ⟨B,hB,hs⟩
    exact ⟨B,hB,fun _ h => hs (mem_canon.mp h).2⟩
  · rintro ⟨B,hB,hs⟩
    exact ⟨B,hB,fun _ h => hs (mem_canon.mpr ⟨cover h,h⟩)⟩

def boundedSynthesize (e : Enumeration S A O) (states : List S) (cmds : List A) (b : Nat)
    (initial : List S) : Option (Result S A O) :=
  Antichain.realize e states cmds (boundedWin e states cmds b) initial

theorem boundedSynthesize_iff (nd : states.Nodup) (preserve : sizePreserving e states cmds b = true)
    (covers : initial ⊆ states) (size : (canon states initial).length ≤ b) :
    (∃ r, boundedSynthesize e states cmds b initial = some r) ↔ canon states initial ∈ win e states cmds := by
  rw [boundedSynthesize, Antichain.realize_some_iff (bounded_profile nd), initial_dom covers]
  constructor
  · rintro ⟨live,hd⟩
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ live
    obtain ⟨B,hB,sub⟩ := Antichain.dominatedBy_iff.mp hd
    exact win_downward (boundedWin_subset_win nd hB) (canon_idem ..)
      (List.ne_nil_of_mem (mem_canon.mpr ⟨covers hs,hs⟩)) sub
  · intro h
    have hc := (mem_allNonemptyBeliefs.mp ((win_sublist e states cmds).subset h)).2
    exact ⟨fun eq => hc (by simp [canon,eq]),
      Antichain.dominatedBy_iff.mpr ⟨_,boundedWin_complete nd preserve h size,List.Subset.refl _⟩⟩

theorem boundedSynthesize_sound {src : Source S A O} (rows : Corresponds src e)
    (nd : states.Nodup) (closed : ClosedStates e states cmds) {r : Result S A O}
    (found : boundedSynthesize e states cmds b initial = some r) :
    certifyInitial e r.ctl r.cert initial r.b0 = true ∧
      ∀ s ∈ initial, ∀ n, Safe src r.ctl n s r.b0 :=
  Antichain.realize_sound rows (bounded_profile nd) closed found

private theorem entrance_profile (nd : states.Nodup) {B : List S}
    (valid : B ∈ allNonemptyBeliefs states)
    (accept : cmds.any (moveOK e states (boundedWin e states cmds b) B) = true) :
    Antichain.Profile e states cmds (boundedWin e states cmds b ++ [B]) := by
  have prof : Antichain.Profile e states cmds (boundedWin e states cmds b) := bounded_profile nd
  constructor
  · intro D h
    rcases List.mem_append.mp h with h | h
    · exact prof.1 D h
    · exact (List.mem_singleton.mp h).symm ▸ valid
  · intro D h
    have stepBody : ∃ a ∈ cmds,
        (∀ s ∈ D, readyTest (e.permitted s a) (e.successors s a) = true) ∧
        ∀ o, postList e states D a o ≠ [] →
          Antichain.dominatedBy (boundedWin e states cmds b) (postList e states D a o) = true := by
      rcases List.mem_append.mp h with h | h
      · exact prof.2 D h
      · rw [List.mem_singleton.mp h]
        obtain ⟨a,ha,ok⟩ := List.any_eq_true.mp accept
        obtain ⟨ready,post⟩ := moveOK_iff.mp ok
        exact ⟨a,ha,ready,fun o hn => Antichain.dominatedBy_iff.mpr ⟨_,post o hn,List.Subset.refl _⟩⟩
    obtain ⟨a,ha,ready,post⟩ := stepBody
    refine ⟨a,ha,ready,fun o hn => ?_⟩
    obtain ⟨D,hD,sub⟩ := Antichain.dominatedBy_iff.mp (post o hn)
    exact Antichain.dominatedBy_iff.mpr ⟨D,List.mem_append_left _ hD,sub⟩

/-- Run the bounded solver and check the represented initial belief once
against that fixed point. The only extra candidate is the entrance itself. -/
def cellSynthesize (e : Enumeration S A O) (states : List S) (cmds : List A) (b : Nat)
    (initial : List S) : Option (Result S A O) :=
  let W := boundedWin e states cmds b
  let B := canon states initial
  if B.isEmpty || !cmds.any (moveOK e states W B) then none
  else Antichain.realize e states cmds (W ++ [B]) initial

private theorem entrance_tests {r : Result S A O} (found : cellSynthesize e states cmds b initial = some r) :
    (canon states initial).isEmpty = false ∧
      cmds.any (moveOK e states (boundedWin e states cmds b) (canon states initial)) = true := by
  unfold cellSynthesize at found
  dsimp only at found
  split at found
  · contradiction
  · rename_i h
    obtain ⟨hn,hg⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
    refine ⟨hn, ?_⟩
    cases test : cmds.any (moveOK e states (boundedWin e states cmds b) (canon states initial)) with
    | false => simp [test] at hg
    | true => rfl

theorem cellSynthesize_iff (nd : states.Nodup) (bound : obsCellBound e states cmds b = true)
    (covers : initial ⊆ states) :
    (∃ r, cellSynthesize e states cmds b initial = some r) ↔ canon states initial ∈ win e states cmds := by
  let B := canon states initial
  let W := boundedWin e states cmds b
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨nonempty,ok⟩ := entrance_tests hr
    exact initial_one_step_sound nd (canon_idem ..) (List.isEmpty_eq_false_iff.mp nonempty)
      (List.any_eq_true.mp ok)
  · intro h
    have valid := (win_sublist e states cmds).subset h
    have live := (mem_allNonemptyBeliefs.mp valid).2
    have accept : cmds.any (moveOK e states W B) = true :=
      List.any_eq_true.mpr ((initial_one_step_iff nd bound (canon_idem ..) live).mp h)
    have coversB : initial ⊆ B := fun _ hs => mem_canon.mpr ⟨covers hs,hs⟩
    have within : Antichain.dominatedBy (W ++ [B]) initial = true :=
      Antichain.dominatedBy_iff.mpr ⟨B,List.mem_append_right _ List.mem_cons_self,coversB⟩
    have nonempty : initial ≠ [] := fun eq => live (by simp [canon,eq])
    obtain ⟨r,hr⟩ := (Antichain.realize_some_iff (entrance_profile nd valid accept)).mpr ⟨nonempty,within⟩
    exact ⟨r,by simpa [cellSynthesize, W, B, List.isEmpty_eq_false_iff.mpr live, accept] using hr⟩

theorem cellSynthesize_sound {src : Source S A O} (rows : Corresponds src e) (nd : states.Nodup)
    (closed : ClosedStates e states cmds) {r : Result S A O}
    (found : cellSynthesize e states cmds b initial = some r) :
    certifyInitial e r.ctl r.cert initial r.b0 = true ∧
      ∀ s ∈ initial, ∀ n, Safe src r.ctl n s r.b0 := by
  obtain ⟨live,ok⟩ := entrance_tests found
  have valid := mem_allNonemptyBeliefs.mpr ⟨canon_idem states initial,List.isEmpty_eq_false_iff.mp live⟩
  apply Antichain.realize_sound rows (entrance_profile nd valid ok) closed
  simpa [cellSynthesize, live, ok] using found

end SourceOracle.Synthesis
