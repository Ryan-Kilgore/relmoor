import TerminalAntichain
import AntichainSynthesize

namespace SourceOracle.Synthesis.Terminal.Antichain
open SourceOracle.Synthesis.Antichain (dominatedBy dominatedBy_iff findCover findCover_some findCover_exists)
open Core3 (Moore)

variable {S A O D : Type*} [DecidableEq S] [DecidableEq O]
variable {e : TermEnum S A O D} {states initial : List S} {cmds : List A} {diags : List D}

/-- A closed cover can widen actual posteriors, but each widened mode must
still have a common truthful stop or a common safe physical command. -/
def Profile (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (F : List (List S)) : Prop :=
  (∀ B ∈ F, B ∈ allNonemptyBeliefs states) ∧
  (∀ B ∈ F, CanWin e states cmds diags (fun C => dominatedBy F C = true) B)

def realize (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (F : List (List S)) (initial : List S) : Option (Result S A O D) :=
  if initial.isEmpty then none else
    (findCover F initial).bind fun b0 =>
      (pick e states cmds diags (dominatedBy F) b0).map
        (build e states cmds diags F (dominatedBy F) (some fun B => (findCover F B).getD b0) b0)

theorem realize_some_iff {F : List (List S)} (good : Profile e states cmds diags F) :
    (∃ r, realize e states cmds diags F initial = some r) ↔
    initial ≠ [] ∧ dominatedBy F initial = true := by
  by_cases live : initial = []
  · simp [realize,live]
  have he := List.isEmpty_eq_false_iff.mpr live
  constructor
  · rintro ⟨r,hr⟩
    cases hf : findCover F initial with
    | none => simp [realize,he,hf] at hr
    | some B =>
      obtain ⟨hB,sub⟩ := findCover_some hf
      exact ⟨live,dominatedBy_iff.mpr ⟨B,hB,sub⟩⟩
  · rintro ⟨_,hd⟩
    obtain ⟨b0,hb0⟩ := findCover_exists hd
    obtain ⟨act,ha⟩ := pick_exists (good.2 b0 (findCover_some hb0).1)
    exact ⟨build e states cmds diags F (dominatedBy F) (some fun B => (findCover F B).getD b0) b0 act,
      by simp [realize,he,hb0,ha]⟩

theorem realize_sound {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) {F : List (List S)}
    (good : Profile e states cmds diags F) {r : Result S A O D}
    (found : realize e states cmds diags F initial = some r) :
    certifyTerminalInitial e r.ctl r.cert initial r.b0 = true ∧
      ∀ s ∈ initial, ∀ n, TerminalSafe src r.ctl n s r.b0 := by
  obtain ⟨live,hd⟩ := (realize_some_iff good).mp ⟨r,found⟩
  obtain ⟨b0,hb0⟩ := findCover_exists hd
  obtain ⟨inF,covers⟩ := findCover_some hb0
  obtain ⟨act,ha⟩ := pick_exists (good.2 b0 inF)
  have eq : build e states cmds diags F (dominatedBy F) (some fun B => (findCover F B).getD b0) b0 act = r := by
    simpa [realize,List.isEmpty_eq_false_iff.mpr live,hb0,ha] using found
  subst r
  have pass := build_invariant closed good.1 good.2 (fallback := act)
    (widen := some fun B => (findCover F B).getD b0) (fun B _ h => by
      obtain ⟨C,hC⟩ := findCover_exists h
      simpa [advance,hC] using findCover_some hC) inF covers live
  exact ⟨pass,certifyTerminalInitial_sound rows pass⟩

def solve (e : TermEnum S A O D) (states : List S) (cmds : List A) (diags : List D)
    (initial : List S) : Option (Result S A O D) :=
  realize e states cmds diags (winning e states cmds diags) initial

theorem profile_winning (closed : ClosedStates e.toEnumeration states cmds) :
    Profile e states cmds diags (winning e states cmds diags) :=
  ⟨fun _ => winning_valid closed,fun _ => winning_closed closed⟩

theorem solve_iff (closed : ClosedStates e.toEnumeration states cmds) (covers : initial ⊆ states) :
    (∃ r, solve e states cmds diags initial = some r) ↔
    (∃ r, synthesize e states cmds diags initial = some r) := by
  rw [solve,realize_some_iff (profile_winning closed),synthesize_some_iff]
  have sub : initial ⊆ canon states initial := fun _ hs => mem_canon.mpr ⟨covers hs,hs⟩
  have back : canon states initial ⊆ initial := fun _ hs => (mem_canon.mp hs).2
  constructor
  · rintro ⟨live,hd⟩
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ live
    have valid := mem_allNonemptyBeliefs.mpr ⟨canon_idem ..,List.ne_nil_of_mem (sub hs)⟩
    obtain ⟨B,hB,inc⟩ := dominatedBy_iff.mp hd
    exact (winning_iff closed valid).mp (dominatedBy_iff.mpr ⟨B,hB,List.Subset.trans back inc⟩)
  · intro h
    have valid := (win_sublist ..).subset h
    obtain ⟨B,hB,inc⟩ := dominatedBy_iff.mp ((winning_iff closed valid).mpr h)
    exact ⟨fun eq => (mem_allNonemptyBeliefs.mp valid).2 (by simp [canon,eq]),
      dominatedBy_iff.mpr ⟨B,hB,List.Subset.trans sub inc⟩⟩

theorem solve_sound {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) {r : Result S A O D}
    (found : solve e states cmds diags initial = some r) :
    certifyTerminalInitial e r.ctl r.cert initial r.b0 = true ∧
      ∀ s ∈ initial, ∀ n, TerminalSafe src r.ctl n s r.b0 :=
  realize_sound rows closed (profile_winning closed) found

theorem solve_complete {src : TermSource S A O D} (rows : TermCorresponds src e)
    (closed : ClosedStates e.toEnumeration states cmds) {M : Type*} (ctl : Moore (Action A D) O M)
    (menu : ∀ m, match ctl.move m with | .cont a => a ∈ cmds | .stop d => d ∈ diags)
    (m0 : M) (live : initial ≠ []) (covers : initial ⊆ states)
    (safe : ∀ s ∈ initial, ∀ n, TerminalSafe src ctl n s m0) :
    ∃ r, solve e states cmds diags initial = some r :=
  (solve_iff closed covers).mpr (synthesize_complete rows closed ctl menu m0 live covers safe)

end SourceOracle.Synthesis.Terminal.Antichain
