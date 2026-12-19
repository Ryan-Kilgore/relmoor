import Dist

namespace Core3

/-- A finite joint law whose positive atoms satisfy `R` and whose pushforwards
have the stated laws. Marginals need not have the same atom presentation. -/
structure Coupling (R : X → Y → Prop) (d₁ : Dist X) (d₂ : Dist Y) where
  joint : Dist (X × Y)
  supp : ∀ z ∈ joint.support, R z.1 z.2
  left_marg : Dist.Same (joint.map Prod.fst) d₁
  right_marg : Dist.Same (joint.map Prod.snd) d₂

theorem coupling_expect_le {R : X → Y → Prop} {d₁ : Dist X} {d₂ : Dist Y}
    (γ : Coupling R d₁ d₂) {f : X → NNQ} {g : Y → NNQ}
    (h : ∀ x y, R x y → f x ≤ g y) : d₁.expect f ≤ d₂.expect g := by
  have hl := γ.left_marg.expect_eq f
  have hr := γ.right_marg.expect_eq g
  rw [Dist.expect_map] at hl hr
  exact NNQ.le_trans (NNQ.le_of_eq (NNQ.eq_symm hl))
    (NNQ.le_trans (Dist.expect_le fun ⟨x,y⟩ hz => h x y (γ.supp (x,y) hz)) (NNQ.le_of_eq hr))

namespace Coupling

def refl (d : Dist X) : Coupling Eq d d where
  joint := d.map fun x => (x,x)
  supp := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Dist.mem_support_map.mp hz
    rfl
  left_marg := by rw [Dist.map_map, Dist.map_id]; exact Dist.Same.refl d
  right_marg := by rw [Dist.map_map, Dist.map_id]; exact Dist.Same.refl d

def symm {R : X → Y → Prop} {d₁ : Dist X} {d₂ : Dist Y} (γ : Coupling R d₁ d₂) :
    Coupling (fun y x => R x y) d₂ d₁ where
  joint := γ.joint.map Prod.swap
  supp := by
    intro z hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := Dist.mem_support_map.mp hz
    exact γ.supp (x,y) hp
  left_marg := by rw [Dist.map_map]; exact γ.right_marg
  right_marg := by rw [Dist.map_map]; exact γ.left_marg

def pure {R : X → Y → Prop} {x : X} {y : Y} (h : R x y) :
    Coupling R (Dist.pure x) (Dist.pure y) where
  joint := Dist.pure (x,y)
  supp := by
    intro z hz
    cases Dist.mem_support_pure.mp hz
    exact h
  left_marg := by rw [Dist.map_pure]; exact Dist.Same.refl _
  right_marg := by rw [Dist.map_pure]; exact Dist.Same.refl _

/-- A positive right outcome has a related positive left outcome. -/
theorem right_support {R : X → Y → Prop} {d₁ : Dist X} {d₂ : Dist Y}
    (γ : Coupling R d₁ d₂) {y : Y} (hy : y ∈ d₂.support) : ∃ x ∈ d₁.support, R x y := by
  obtain ⟨z,hz,rfl⟩ := Dist.mem_support_map.mp ((γ.right_marg.mem_support_iff y).mpr hy)
  exact ⟨z.1, (γ.left_marg.mem_support_iff z.1).mp (Dist.mem_support_map.mpr ⟨z,hz,rfl⟩), γ.supp z hz⟩

end Coupling
end Core3
