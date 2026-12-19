import Dist
import Terminal

namespace SourceOracle
open Core3 (Dist)

/-- The scheduler chooses one branch; only then is its paired outcome sampled. -/
structure SegalaEnum (S A O D : Type*) where
  branches : S → A → List (Dist (O × S))
  permitted : S → A → Bool
  terminal : S → D → Bool

namespace SegalaEnum

def toTermEnum (e : SegalaEnum S A O D) : TermEnum S A O D where
  successors s a := (e.branches s a).flatMap Dist.support
  permitted := e.permitted
  terminal := e.terminal

/-- Ordinary possibilistic rows embed as lists of Dirac branches. -/
def ofTermEnum (e : TermEnum S A O D) : SegalaEnum S A O D where
  branches s a := (e.successors s a).map Dist.pure
  permitted := e.permitted
  terminal := e.terminal

theorem mem_successors {e : SegalaEnum S A O D} {s : S} {a : A} {z : O × S} :
    z ∈ e.toTermEnum.successors s a ↔ ∃ d ∈ e.branches s a, z ∈ d.support := List.mem_flatMap

theorem mem_ofTermEnum {e : TermEnum S A O D} {s : S} {a : A} {z : O × S} :
    z ∈ (ofTermEnum e).toTermEnum.successors s a ↔ z ∈ e.successors s a := by
  simp only [mem_successors, ofTermEnum, List.mem_map]
  constructor
  · rintro ⟨d,⟨y,hy,rfl⟩,hz⟩
    cases Dist.mem_support_pure.mp hz
    exact hy
  · intro hz
    exact ⟨Dist.pure z,⟨z,hz,rfl⟩,Dist.mem_support_pure.mpr rfl⟩

theorem ready_iff {src : TermSource S A O D} {e : SegalaEnum S A O D}
    (h : TermCorresponds src e.toTermEnum) (s : S) (a : A) :
    Ready src.toSource s a ↔ e.permitted s a = true ∧ e.branches s a ≠ [] := by
  constructor
  · rintro ⟨hp,o,t,he⟩
    obtain ⟨d,hd,_⟩ := mem_successors.mp ((h.1.1 ..).mpr he)
    exact ⟨(h.1.2 ..).mpr hp, fun he => by rw [he] at hd; cases hd⟩
  · rintro ⟨hp,hn⟩
    refine ⟨(h.1.2 ..).mp hp,?_⟩
    cases hs : e.branches s a with
    | nil => exact False.elim (hn hs)
    | cons d ds =>
      obtain ⟨⟨o,t⟩,hz⟩ := d.exists_mem_support
      exact ⟨o,t,(h.1.1 ..).mp (mem_successors.mpr ⟨d,hs ▸ List.mem_cons_self,hz⟩)⟩

end SegalaEnum
end SourceOracle
