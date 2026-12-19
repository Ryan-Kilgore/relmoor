import Spine

namespace Core3

universe u v w x y z k

/-- A deterministic Moore coalgebra with an explicitly chosen memory carrier. -/
structure Moore (A : Type v) (O : Type w) (M : Type u) where
  move : M → A
  update : M → O → M

namespace Moore

variable {A : Type v} {O : Type w} {M : Type u}

/-- The output tree of all finite future observation histories. -/
def history : Moore A O (List O → A) where
  move h := h []
  update h o := fun os => h (o :: os)

/-- Run a finite sequence of observations from a memory state. -/
def run (c : Moore A O M) : M → List O → M
  | m, [] => m
  | m, o :: os => run c (c.update m o) os

/-- The canonical coalgebra map into the history coalgebra. -/
def unfold (c : Moore A O M) (m : M) : List O → A :=
  fun os => c.move (c.run m os)

@[simp] theorem unfold_move (c : Moore A O M) (m : M) :
    history.move (c.unfold m) = c.move m := rfl

@[simp] theorem unfold_update (c : Moore A O M) (m : M) (o : O) :
    history.update (c.unfold m) o = c.unfold (c.update m o) := rfl

/-- A map into history commuting with both Moore operations is unique. -/
theorem unfold_unique (c : Moore A O M) (f : M → List O → A)
    (hmove : ∀ m, history.move (f m) = c.move m)
    (hupdate : ∀ m o, history.update (f m) o = f (c.update m o)) :
    f = c.unfold := by
  funext m os
  induction os generalizing m with
  | nil => exact hmove m
  | cons o os ih =>
      calc
        f m (o :: os) = f (c.update m o) os := congrFun (hupdate m o) os
        _ = c.unfold (c.update m o) os := ih _
        _ = c.unfold m (o :: os) := rfl

/-- Existence and uniqueness of the history coalgebra morphism. -/
theorem history_final (c : Moore A O M) :
    ∃! f : M → List O → A,
      (∀ m, history.move (f m) = c.move m) ∧
      (∀ m o, history.update (f m) o = f (c.update m o)) := by
  refine ⟨c.unfold, ⟨c.unfold_move, c.unfold_update⟩, ?_⟩
  intro f hf
  exact c.unfold_unique f hf.1 hf.2

/-- Translate commands forward and observations backward, retaining the memory type. -/
def map {B : Type x} {P : Type y} (send : A → B) (read : A → P → O)
    (c : Moore A O M) : Moore B P M where
  move m := send (c.move m)
  update m p := c.update m (read (c.move m) p)

@[simp] theorem map_move {B : Type x} {P : Type y} (send : A → B)
    (read : A → P → O) (c : Moore A O M) (m : M) :
    (c.map send read).move m = send (c.move m) := rfl

@[simp] theorem map_update {B : Type x} {P : Type y} (send : A → B)
    (read : A → P → O) (c : Moore A O M) (m : M) (p : P) :
    (c.map send read).update m p = c.update m (read (c.move m) p) := rfl

@[simp] theorem map_id (c : Moore A O M) :
    c.map id (fun _ o => o) = c := by
  cases c
  rfl

@[simp] theorem map_comp {B : Type x} {P : Type y} {C : Type z} {Q : Type k}
    (s : A → B) (r : A → P → O) (t : B → C) (q : B → Q → P)
    (c : Moore A O M) :
    (c.map s r).map t q = c.map (fun a => t (s a))
      (fun a o => r a (q (s a) o)) := rfl

/-- The carrier is definitionally unchanged, hence so is its cardinality. -/
abbrev Memory (_c : Moore A O M) : Type u := M

@[simp] theorem map_memory {B : Type x} {P : Type y} (send : A → B)
    (read : A → P → O) (c : Moore A O M) :
    (c.map send read).Memory = c.Memory := rfl

/-- A supplied numbering by `Fin n` is reused verbatim, without choosing
an enumeration or computing cardinality from an abstract finite type. -/
theorem map_finite_iff {B : Type x} {P : Type y} (send : A → B)
    (read : A → P → O) (c : Moore A O M) (n : Nat) :
    Nonempty ((c.map send read).Memory ≃ Fin n) ↔ Nonempty (c.Memory ≃ Fin n) := Iff.rfl

/-- A game map acts through its command and observation translations alone. -/
def mapGame {G H : Arena.{k,v,w}} (f : GameMap G H)
    (c : Moore G.Cmd G.Obs M) : Moore H.Cmd H.Obs M :=
  c.map f.send f.read

@[simp] theorem mapGame_move {G H : Arena.{k,v,w}} (f : GameMap G H)
    (c : Moore G.Cmd G.Obs M) (m : M) :
    (c.mapGame f).move m = f.send (c.move m) := rfl

@[simp] theorem mapGame_update {G H : Arena.{k,v,w}} (f : GameMap G H)
    (c : Moore G.Cmd G.Obs M) (m : M) (o : H.Obs) :
    (c.mapGame f).update m o = c.update m (f.read (c.move m) o) := rfl

end Moore
end Core3
