import Mathlib.Basic.Rel
import Mathlib.CategoryTheory.Category.Basic

namespace Core3
open scoped SetRel
universe u v w

abbrev Step (S : Type u) (A : Type v) (O : Type w) := S → A → O → S → Prop

structure Plant (A : Type v) (E : Type w) where
  State : Type u
  step : Step State A E

structure Arena where
  State : Type u
  Cmd : Type v
  Obs : Type w
  step : Step State Cmd Obs
  valid : State → Prop
  closed : ∀ {s a o t}, valid s → step s a o t → valid t
  allow : State → Set Cmd

def Arena.Ready (G : Arena) (s : G.State) (a : G.Cmd) : Prop :=
  a ∈ G.allow s ∧ ∃ o t, G.step s a o t

@[ext] structure GameMap (G H : Arena.{u,v,w}) where
  R : SetRel G.State H.State
  send : G.Cmd → H.Cmd
  read : G.Cmd → H.Obs → G.Obs
  valid_dom : ∀ {s t}, s ~[R] t → G.valid s ∧ H.valid t
  ready : ∀ {s t a}, s ~[R] t → G.Ready s a → H.Ready t (send a)
  back : ∀ {s t a o t'}, s ~[R] t → G.Ready s a → H.step t (send a) o t' →
    ∃ s', G.step s a (read a o) s' ∧ s' ~[R] t'

namespace GameMap
variable {G H J : Arena.{u,v,w}}

def identity (G : Arena) : GameMap G G where
  R := {p | p.1 = p.2 ∧ G.valid p.1}
  send := id
  read := fun _ => id
  valid_dom := by rintro s t ⟨(e : s = t),h⟩; exact ⟨h,e ▸ h⟩
  ready := by rintro s t a ⟨(e : s = t),_⟩ h; exact e ▸ h
  back := by
    rintro s t a o t' ⟨(e : s = t),h⟩ _ edge
    subst t; exact ⟨t',edge,rfl,G.closed h edge⟩

def comp (f : GameMap G H) (g : GameMap H J) : GameMap G J where
  R := f.R ○ g.R
  send := g.send ∘ f.send
  read := fun a => f.read a ∘ g.read (f.send a)
  valid_dom := by rintro _ _ ⟨_,h,k⟩; exact ⟨(f.valid_dom h).1,(g.valid_dom k).2⟩
  ready := by rintro _ _ _ ⟨_,h,k⟩ hr; exact g.ready k (f.ready h hr)
  back := by
    rintro _ _ _ _ _ ⟨_,h,k⟩ hr edge
    obtain ⟨y,ey,ry⟩ := g.back k (f.ready h hr) edge
    obtain ⟨x,ex,rx⟩ := f.back h hr ey
    exact ⟨x,ex,y,rx,ry⟩

end GameMap

instance : CategoryTheory.Category Arena.{u,v,w} where
  Hom := GameMap
  id := GameMap.identity
  comp := GameMap.comp
  id_comp f := by
    refine GameMap.ext ?_ rfl rfl
    ext ⟨s,t⟩; constructor
    · rintro ⟨m,⟨(e : s = m),_⟩,h⟩; exact e ▸ h
    · intro h; exact ⟨s,⟨rfl,(f.valid_dom h).1⟩,h⟩
  comp_id f := by
    refine GameMap.ext ?_ rfl rfl
    ext ⟨s,t⟩; constructor
    · rintro ⟨m,h,(e : m = t),_⟩; exact e ▸ h
    · intro h; exact ⟨t,h,rfl,(f.valid_dom h).2⟩
  assoc f g h := by
    refine GameMap.ext ?_ rfl rfl
    apply Set.ext
    rintro ⟨s,t⟩
    exact ⟨fun ⟨y,⟨x,r,q⟩,p⟩ => ⟨x,r,y,q,p⟩, fun ⟨x,r,y,q,p⟩ => ⟨y,⟨x,r,q⟩,p⟩⟩


end Core3
