import ProgressExtract
import AntichainProgress
import AntichainSynthesize

namespace SourceOracle.Synthesis.Terminal.Progress
open Core3 (Moore)

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states initial : List S} {cmds : List A} {diags : List D}

private def exactCover : LayerCover S where
  fits F B := decide (B ∈ F)
  choose F B := if B ∈ F then some B else none
  sound := by
    intro F B C h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨by assumption,List.Subset.refl _⟩
    · contradiction
  complete h := ⟨_, ite_eq_left (of_decide_eq_true h)⟩
  self h := decide_eq_true h

def lfpSynthesize (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (initial : List S) : Option (RankedResult S A O D) :=
  fromLayers e states cmds diags exactCover (layers e states cmds diags) (canon states initial)

private theorem profile : LayerProfile e states cmds diags exactCover (layers e states cmds diags) := by
  refine ⟨fun _ => layers_valid, ?_, ?_⟩
  · intro F B hF _ hB
    have hb : B ∈ F := of_decide_eq_true hB
    rw [layers_indexed hF] at hb
    exact (mem_lfpLayer_zero.mp hb).2
  · intro i G F B hG hF _ hB
    have hb : B ∈ F := of_decide_eq_true hB
    rw [layers_indexed hF] at hb
    simpa only [exactCover,decide_eq_true_eq,layers_indexed hG] using (mem_lfpLayer_succ.mp hb).2

theorem lfpSynthesize_some_iff : (∃ r, lfpSynthesize e states cmds diags initial = some r) ↔
    canon states initial ∈ lfpWin e states cmds diags := by
  rw [lfpSynthesize,fromLayers_some_iff profile layers_last]
  let B := canon states initial
  constructor
  · rintro ⟨_,C,h⟩
    change (if B ∈ lfpWin e states cmds diags then some B else none) = some C at h
    split at h <;> first | assumption | contradiction
  · intro hb
    exact ⟨(mem_allNonemptyBeliefs.mp (lfpWin_valid hb)).2,B,ite_eq_left hb⟩

theorem lfpSynthesize_sound {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) (covers : initial ⊆ states)
    {r} (found : lfpSynthesize e states cmds diags initial = some r) :
    certifyRankInitial e r.ctl r.cert r.rank initial r.b0 = true ∧
      ∀ s ∈ initial, ReachesStop src r.ctl (r.rank r.b0) s r.b0 := by
  have live := (mem_allNonemptyBeliefs.mp (lfpWin_valid (lfpSynthesize_some_iff.mp ⟨r,found⟩))).2
  exact fromLayers_sound rows closed profile (fun _ hs => mem_canon.mpr ⟨covers hs,hs⟩)
    (fun eq => live (by simp [canon,eq])) found

theorem lfpSynthesize_complete {src : TermSource S A O D} (rows : TermCorresponds src e)
    (_closed : ClosedStates e.toEnumeration states cmds) {M : Type*} (ctl : Moore (Action A D) O M)
    (menu : ∀ m, match ctl.move m with | .cont a => a ∈ cmds | .stop d => d ∈ diags)
    (m0 : M) (live : initial ≠ []) (covers : initial ⊆ states) {k : Nat}
    (progress : ∀ s ∈ initial, ReachesStop src ctl k s m0) :
    canon states initial ∈ lfpWin e states cmds diags ∧ ∃ r, lfpSynthesize e states cmds diags initial = some r := by
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ live
  have h : s ∈ canon states initial := mem_canon.mpr ⟨covers hs,hs⟩
  have valid := mem_allNonemptyBeliefs.mpr ⟨canon_idem states initial,List.ne_nil_of_mem h⟩
  have win := lfpLayer_subset_lfpWin k (reachesStop_mem_lfpLayer rows ctl menu valid
    (fun _ hb => progress _ (mem_canon.mp hb).2))
  exact ⟨win,lfpSynthesize_some_iff.mpr win⟩

theorem lfpSynthesize_nil (closed : ClosedStates e.toEnumeration states cmds) :
    lfpSynthesize e states cmds [] initial = none := by
  cases h : lfpSynthesize e states cmds [] initial with
  | none => rfl
  | some r =>
    have hw := lfpSynthesize_some_iff.mp ⟨r,h⟩
    rw [lfpWin_nil closed] at hw
    exact False.elim (List.not_mem_nil hw)

end SourceOracle.Synthesis.Terminal.Progress

namespace SourceOracle.Synthesis.Terminal.AntichainProgress
open Core3 (Moore)
open SourceOracle.Synthesis.Antichain (dominatedBy dominatedBy_iff findCover findCover_exists findCover_some)
open Progress (RankedResult LayerCover LayerProfile fromLayers fromLayers_some_iff fromLayers_sound)

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states initial : List S} {cmds : List A} {diags : List D}

private def ceilingCover : LayerCover S where
  fits := dominatedBy
  choose := findCover
  sound := findCover_some
  complete := findCover_exists
  self h := dominatedBy_iff.mpr ⟨_,h,List.Subset.refl _⟩

def solve (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (initial : List S) : Option (RankedResult S A O D) :=
  fromLayers e states cmds diags ceilingCover (layers e states cmds diags) initial

private theorem profile (closed : ClosedStates e.toEnumeration states cmds) :
    LayerProfile e states cmds diags ceilingCover (layers e states cmds diags) := by
  refine ⟨fun _ => layers_valid closed, ?_, ?_⟩
  · intro F B hF valid hB
    exact (Progress.mem_lfpLayer_zero.mp ((layers_indexed closed hF valid).mp hB)).2
  · intro i G F B hG hF valid hB
    have step := (Progress.mem_lfpLayer_succ.mp ((layers_indexed closed hF valid).mp hB)).2
    rcases step with stop | ⟨a,ha,ready,post⟩
    · exact Or.inl stop
    · exact Or.inr ⟨a,ha,ready,fun o hn =>
        (layers_indexed closed hG (mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,hn⟩)).mpr (post o hn)⟩

private theorem solve_cover_iff (closed : ClosedStates e.toEnumeration states cmds) :
    (∃ r, solve e states cmds diags initial = some r) ↔
    initial ≠ [] ∧ dominatedBy (winning e states cmds diags) initial = true := by
  rw [solve,fromLayers_some_iff (profile closed) layers_last]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨C,hC⟩ => dominatedBy_iff.mpr ⟨C,(findCover_some hC).1,(findCover_some hC).2⟩,
    findCover_exists⟩

theorem solve_iff (closed : ClosedStates e.toEnumeration states cmds) (covers : initial ⊆ states) :
    (∃ r, solve e states cmds diags initial = some r) ↔
    (∃ r, Progress.lfpSynthesize e states cmds diags initial = some r) := by
  rw [solve_cover_iff closed,Progress.lfpSynthesize_some_iff]
  have sub : initial ⊆ canon states initial := fun _ hs => mem_canon.mpr ⟨covers hs,hs⟩
  have back : canon states initial ⊆ initial := fun _ hs => (mem_canon.mp hs).2
  constructor
  · rintro ⟨live,hd⟩
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ live
    have valid := mem_allNonemptyBeliefs.mpr ⟨canon_idem ..,List.ne_nil_of_mem (sub hs)⟩
    obtain ⟨B,hB,inc⟩ := dominatedBy_iff.mp hd
    exact (winning_iff closed valid).mp (dominatedBy_iff.mpr ⟨B,hB,List.Subset.trans back inc⟩)
  · intro h
    have valid := Progress.lfpWin_valid h
    obtain ⟨B,hB,inc⟩ := dominatedBy_iff.mp ((winning_iff closed valid).mpr h)
    exact ⟨fun eq => (mem_allNonemptyBeliefs.mp valid).2 (by simp [canon,eq]),
      dominatedBy_iff.mpr ⟨B,hB,List.Subset.trans sub inc⟩⟩

theorem solve_sound {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) {r}
    (found : solve e states cmds diags initial = some r) :
    certifyRankInitial e r.ctl r.cert r.rank initial r.b0 = true ∧
      ∀ s ∈ initial, ReachesStop src r.ctl (r.rank r.b0) s r.b0 :=
  fromLayers_sound rows closed (profile closed) (List.Subset.refl _)
    ((solve_cover_iff closed).mp ⟨r,found⟩).1 found

theorem solve_complete {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) {M : Type*} (ctl : Moore (Action A D) O M)
    (menu : ∀ m, match ctl.move m with | .cont a => a ∈ cmds | .stop d => d ∈ diags)
    (m0 : M) (live : initial ≠ []) (covers : initial ⊆ states) {k : Nat}
    (progress : ∀ s ∈ initial, ReachesStop src ctl k s m0) :
    ∃ r, solve e states cmds diags initial = some r :=
  (solve_iff closed covers).mpr (Progress.lfpSynthesize_complete rows closed ctl menu m0 live covers progress).2

end SourceOracle.Synthesis.Terminal.AntichainProgress
