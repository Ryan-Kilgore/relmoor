import AntichainSynthesize

namespace SourceOracle.Synthesis.Disclosure

open Antichain (dominatedBy dominatedBy_iff findCover findCover_some findCover_exists)

variable {S : Type*} [DecidableEq S] {m k : Nat}

/-- Each mandatory cell is assigned one of `k` codes. A used code must cover
whole cells; replacing a code by an unused one is represented by `none`. -/
def KCover (cell : Fin m → List S) (F : List (List S)) (k : Nat) : Prop :=
  ∃ code : Fin k → Option (List S),
    (∀ i B, code i = some B → B ∈ F) ∧
    ∀ w, ∃ i B, code i = some B ∧ cell w ⊆ B

private def coverSearch (F : List (List S)) : Nat → List (List S) → Bool
  | 0, cells => cells.isEmpty
  | k+1, cells =>
    cells.isEmpty ||
      (F.any fun B => coverSearch F k (cells.filter (fun C => !C.all (fun s => decide (s ∈ B))))) ||
      coverSearch F k cells

private theorem coverSearch_iff (F : List (List S)) (k : Nat) (cells : List (List S)) :
    coverSearch F k cells = true ↔
      ∃ code : Fin k → Option (List S),
        (∀ i B, code i = some B → B ∈ F) ∧
        ∀ C ∈ cells, ∃ i B, code i = some B ∧ C ⊆ B := by
  induction k generalizing cells with
  | zero =>
    simp only [coverSearch, List.isEmpty_iff]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => i.elim0, fun _ h => nomatch h⟩
    · rintro ⟨_, _, covers⟩
      by_cases hn : cells = []
      · exact hn
      · obtain ⟨C,hC⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨i,_,_,_⟩ := covers C hC
        exact i.elim0
  | succ k ih =>
    simp only [coverSearch, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, ih]
    constructor
    · rintro ((he | ⟨B,hB,code,valid,covers⟩) | ⟨code,valid,covers⟩)
      · subst cells
        refine ⟨fun _ => none, ?_, ?_⟩
        · intro _ _ h; cases h
        · intro _ h; cases h
      · refine ⟨Fin.cases (some B) code, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => valid j) i
          intro D hd
          exact (Option.some.inj hd) ▸ hB
        · intro C hC
          by_cases test : C.all (fun s => decide (s ∈ B)) = true
          · exact ⟨0,B,rfl,fun _ hs => of_decide_eq_true (List.all_eq_true.mp test _ hs)⟩
          · have left : C ∈ cells.filter (fun C => !C.all (fun s => decide (s ∈ B))) := by
              apply List.mem_filter.mpr ⟨hC, ?_⟩
              rw [Bool.eq_false_iff.mpr test]
              rfl
            obtain ⟨i,D,hd,inc⟩ := covers C left
            exact ⟨i.succ,D,hd,inc⟩
      · refine ⟨Fin.cases none code, ?_, ?_⟩
        · intro i; exact Fin.cases (fun _ h => nomatch h) (fun j => valid j) i
        · intro C hC
          obtain ⟨i,B,hB,sub⟩ := covers C hC
          exact ⟨i.succ,B,hB,sub⟩
    · rintro ⟨code,valid,covers⟩
      cases h : code 0 with
      | none =>
        apply Or.inr
        refine ⟨fun i => code i.succ, fun i => valid i.succ, ?_⟩
        intro C hC
        obtain ⟨i,B,hB,sub⟩ := covers C hC
        refine Fin.cases ?_ (fun j compat => ⟨j,B,compat,sub⟩) i hB
        intro compat; rw [h] at compat; cases compat
      | some B =>
        apply Or.inl ∘ Or.inr
        refine ⟨B,valid 0 B h,fun i => code i.succ,fun i => valid i.succ,?_⟩
        intro C hC
        obtain ⟨base, tests⟩ := List.mem_filter.mp hC
        obtain ⟨i,D,hD,sub⟩ := covers C base
        refine Fin.cases ?_ (fun j compat => ⟨j,D,compat,sub⟩) i hD
        intro compat
        have eq := Option.some.inj (h.symm.trans compat)
        subst D
        have yes := List.all_eq_true.mpr (fun _ hs => decide_eq_true (sub hs))
        simp [yes] at tests

def kCover (cell : Fin m → List S) (F : List (List S)) (k : Nat) : Bool :=
  coverSearch F k ((List.finRange m).map cell)

theorem kCover_iff (cell : Fin m → List S) (F : List (List S)) (k : Nat) :
    kCover cell F k = true ↔ KCover cell F k := by
  rw [kCover, coverSearch_iff]
  constructor
  · rintro ⟨code, valid, covers⟩
    exact ⟨code,valid,fun w => covers (cell w) (List.mem_map.mpr ⟨w,List.mem_finRange w,rfl⟩)⟩
  · rintro ⟨code, valid, covers⟩
    refine ⟨code,valid,?_⟩
    intro C hC
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hC
    exact covers w

variable {A O : Type*} [DecidableEq O]
variable {e : Enumeration S A O} {states : List S} {cmds : List A}

def decideDisclosure (e : Enumeration S A O) (states : List S) (cmds : List A)
    (cell : Fin m → List S) (k : Nat) : Bool :=
  kCover cell (Antichain.winning e states cmds) k

/-- Enlarge each used winning row to one computed maximal winning row;
unused codes and assignments of whole cells retain their meaning. -/
theorem decideDisclosure_iff (closed : ClosedStates e states cmds) (cell : Fin m → List S) :
    decideDisclosure e states cmds cell k = true ↔ KCover cell (win e states cmds) k := by
  rw [decideDisclosure, kCover_iff]
  constructor
  · rintro ⟨code,valid,covers⟩
    refine ⟨code, ?_, covers⟩
    intro i B hB
    have inMax := valid i B hB
    exact (Antichain.winning_iff closed (Antichain.winning_valid closed inMax)).mp
      (dominatedBy_iff.mpr ⟨B,inMax,List.Subset.refl _⟩)
  · rintro ⟨code,valid,covers⟩
    let F := Antichain.winning e states cmds
    let larger := fun i => (code i).bind (findCover F)
    refine ⟨larger, ?_, ?_⟩
    · intro i B hB
      cases h : code i with
      | none => simp [larger,h] at hB
      | some C => exact (findCover_some (by simpa [larger,h] using hB)).1
    · intro w
      obtain ⟨i,B,hB,sub⟩ := covers w
      have hw := valid i B hB
      obtain ⟨D,hD⟩ := findCover_exists ((Antichain.winning_iff closed
        ((win_sublist e states cmds).subset hw)).mpr hw)
      exact ⟨i,D,by simpa [larger,hB] using hD,List.Subset.trans sub (findCover_some hD).2⟩

private def threeWorlds (w : Fin 3) : List (Fin 3) := [w]

-- Overlapping rows cover all three worlds using two codes, but not one.
example : kCover threeWorlds [[0,1],[1,2]] 2 = true ∧
    kCover threeWorlds [[0,1],[1,2]] 1 = false := by decide

end SourceOracle.Synthesis.Disclosure
