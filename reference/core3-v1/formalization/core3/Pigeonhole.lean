import Moore
import FlagVector

namespace SourceOracle.Contracts

/-- Remove the last input and its image. Move the top output into the vacated
slot first, then restrict the remaining outputs to the smaller initial segment. -/
theorem pigeonhole {k : Nat} (f : Fin (k+1) → Fin k) : ∃ i j, i ≠ j ∧ f i = f j := by
  induction k with
  | zero => exact Fin.elim0 (f 0)
  | succ k ih =>
    let last := Fin.last (k+1)
    let pivot := f last
    let top := Fin.last k
    let hits := (List.finRange (k+1)).any (fun i => decide (f i.castSucc = pivot))
    by_cases found : hits = true
    · obtain ⟨i,_,he⟩ := List.any_eq_true.mp found
      refine ⟨i.castSucc,last,?_,of_decide_eq_true he⟩
      intro eq
      exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val eq)
    · have absent (i : Fin (k+1)) : f i.castSucc ≠ pivot := fun he =>
        found (List.any_eq_true.mpr ⟨i,List.mem_finRange i,decide_eq_true he⟩)
      let moved (x : Fin (k+1)) := if x = top then pivot else x
      have below (i : Fin (k+1)) : (moved (f i.castSucc)).val < k := by
        apply Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (moved (f i.castSucc)).isLt)
        intro e
        have eq : moved (f i.castSucc) = top := Fin.ext e
        by_cases hi : f i.castSucc = top
        · exact absent i (hi.trans ((ite_eq_left hi).symm.trans eq).symm)
        · exact hi ((ite_eq_right hi).symm.trans eq)
      let small (i : Fin (k+1)) : Fin k := ⟨(moved (f i.castSucc)).val,below i⟩
      obtain ⟨i,j,ne,his⟩ := ih small
      have same : moved (f i.castSucc) = moved (f j.castSucc) :=
        Fin.ext (congrArg (fun x : Fin k => x.val) his)
      refine ⟨i.castSucc,j.castSucc,fun eq => ne (Fin.castSucc_inj.mp eq),?_⟩
      by_cases hi : f i.castSucc = top <;> by_cases hj : f j.castSucc = top
      · exact hi.trans hj.symm
      · exact False.elim (absent j ((ite_eq_right hj).symm.trans (same.symm.trans (ite_eq_left hi))))
      · exact False.elim (absent i ((ite_eq_right hi).symm.trans (same.trans (ite_eq_left hj))))
      · exact (ite_eq_right hi).symm.trans (same.trans (ite_eq_right hj))

/-- Every mode assignment below the subset count identifies two subsets
that disagree on at least one common query. -/
theorem subset_collision (f : (Fin m → Bool) → Fin k) (small : k < 2^m) :
    ∃ u v : Fin m → Bool, u ≠ v ∧ f u = f v ∧ ∃ i, u i ≠ v i := by
  have bound : k+1 ≤ (FlagVector.all m).length :=
    FlagVector.length_all m ▸ Nat.succ_le_of_lt small
  let values (i : Fin (k+1)) : Fin m → Bool := (FlagVector.all m)[i.val]'(i.isLt.trans_le bound)
  obtain ⟨i,j,distinct,merged⟩ := pigeonhole (fun i => f (values i))
  have neq : values i ≠ values j := fun h => distinct (Fin.ext
    ((FlagVector.nodup_all m).getElem_inj.mp h))
  refine ⟨values i,values j,neq,merged,?_⟩
  let different (p : Fin m) := decide (values i p ≠ values j p)
  by_cases hit : (List.finRange m).any different = true
  · obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hit
    exact ⟨p,of_decide_eq_true hp⟩
  · apply False.elim
    apply neq
    funext p
    by_cases he : values i p = values j p
    · exact he
    · exact False.elim (hit (List.any_eq_true.mpr ⟨p,List.mem_finRange p,decide_eq_true he⟩))

namespace ExactDedup
open Core3 (Moore)

/-- Inputs to `update` are records, not queries. The output is a read-only
function of the current mode and query identity, with no history oracle. -/
abbrev Controller (k : Nat) := Moore (Nat → Bool) Nat (Fin k)

def Correct (ctl : Controller k) (initial : Fin k) : Prop :=
  ∀ records y, ctl.unfold initial records y = true ↔ y ∈ records

theorem singleton_collision (ctl : Controller k) (initial : Fin k) :
    ∃ i j : Fin (k+1), i ≠ j ∧ ctl.run initial [i.val] = ctl.run initial [j.val] ∧
      i.val ∈ [i.val] ∧ i.val ∉ [j.val] := by
  obtain ⟨i,j,ne,collision⟩ := pigeonhole (fun i => ctl.run initial [i.val])
  exact ⟨i,j,ne,collision,List.mem_cons_self,fun eq => ne (Fin.ext (List.mem_singleton.mp eq))⟩

theorem no_finite_exact_dedup (k : Nat) (ctl : Controller k) (initial : Fin k) :
    ¬ Correct ctl initial := by
  intro correct
  obtain ⟨i,j,_,merged,yes,no⟩ := singleton_collision ctl initial
  have answer : ctl.unfold initial [i.val] i.val = true := (correct _ _).mpr yes
  change ctl.move (ctl.run initial [i.val]) i.val = true at answer
  rw [merged] at answer
  exact no ((correct _ _).mp answer)

end ExactDedup
end SourceOracle.Contracts
