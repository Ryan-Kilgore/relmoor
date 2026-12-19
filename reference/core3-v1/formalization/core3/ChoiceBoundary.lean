import Prefix

/-! A necessary consequence of the requested general safety equivalence. No
complete-lattice instance, strategy extraction, or classical reasoning is used
in the reduction. `Extract` is a hypothesis, not an axiom of this file. -/
namespace Core3.ChoiceBoundary
universe u v

/-- Spelled pointwise so the question does not presuppose a particular
construction of the powerset complete lattice. These are the clauses of the
compulsory predecessor: every *nonempty* successor belief needs a certificate. -/
def Closed (G : Arena) (X : Set (Set G.State)) : Prop :=
  ∀ K ∈ X, K.Nonempty ∧ ∃ a, (∀ s ∈ K, G.Ready s a) ∧ ∀ o,
    let D : Set G.State := {t | ∃ s ∈ K, G.step s a o t}
    D.Nonempty → D ∈ X

/-- We need only the forward implication from a postfixed family containing K,
not the full equivalence or any specific choice of a greatest fixed point. -/
def Extract := ∀ (G : Arena.{u,v,u}) (K : Set G.State) (X : Set (Set G.State)),
  Closed G X → K ∈ X → ∃ p : Policy G, ∀ s ∈ K, SafeFrom G p s

/-- First the opponent announces any index; thereafter that index persists.
After announcing i exactly the commands in its menu are permitted. -/
def fork {I : Type u} {A : Type v} (menu : I → A → Prop) : Arena.{u,v,u} where
  State := Option I
  Cmd := A
  Obs := I
  valid _ := True
  closed := fun _ _ => trivial
  step s _ i t := (s = none ∨ s = some i) ∧ t = some i
  allow s a := match s with | none => True | some i => menu i a

private theorem pointed_choice (extract : Extract.{u,v}) {I : Type u} {A : Type v}
    (i₀ : I) (menu : I → A → Prop) (live : ∀ i, ∃ a, menu i a) :
    ∃ f : I → A, ∀ i, menu i (f i) := by
  let G := fork menu
  -- Using inhabited subsets of singletons avoids both extensional equality of
  -- belief sets and deciding emptiness of an arbitrary row.
  let X : Set (Set G.State) := fun B => B.Nonempty ∧ ∃ z, ∀ s ∈ B, s = z
  have closed : Closed G X := by
    rintro B ⟨ne,z,constant⟩
    have enabled (s : G.State) (a : A) : ∃ i t, G.step s a i t := by
      cases s with
      | none => exact ⟨i₀,some i₀,Or.inl rfl,rfl⟩
      | some i => exact ⟨i,some i,Or.inr rfl,rfl⟩
    have permitted : ∃ a, a ∈ G.allow z := by
      cases z with
      | none => obtain ⟨a,_⟩ := live i₀; exact ⟨a,trivial⟩
      | some i => exact live i
    obtain ⟨a,ha⟩ := permitted
    refine ⟨ne,a,fun s hs => ⟨(constant s hs).symm ▸ ha,enabled s a⟩,?_⟩
    intro i D hD
    exact ⟨hD,some i,fun _ ⟨_,_,edge⟩ => edge.2⟩
  have start : ({none} : Set G.State) ∈ X :=
    ⟨⟨none,rfl⟩,none,fun _ h => h⟩
  obtain ⟨p,safe⟩ := extract G {none} X closed start
  refine ⟨fun i => p [i],fun i => ?_⟩
  have e : G.step none (p []) i (some i) := ⟨Or.inl rfl,rfl⟩
  have path : Trace G p none [(i,some i)] (some i) := Trace.snoc Trace.nil e
  exact (safe none rfl [i] (some i) ⟨_,path,rfl⟩).1

/-- Every inhabited family of menus has a simultaneous selector. Padding with
a dummy index and command removes even the pointed/inhabited type assumptions. -/
theorem extraction_implies_choice (extract : Extract.{u,v}) {I : Type u} {A : Type v}
    (P : I → A → Prop) (live : ∀ i, ∃ a, P i a) : ∃ f : I → A, ∀ i, P i (f i) := by
  let menu : Option I → Option A → Prop
    | none, _ => True
    | some i, some a => P i a
    | some _, none => False
  have allLive (i) : ∃ a, menu i a := by
    cases i with
    | none => exact ⟨none,trivial⟩
    | some i => obtain ⟨a,h⟩ := live i; exact ⟨some a,h⟩
  obtain ⟨f,h⟩ := pointed_choice extract none menu allLive
  let decode (i : I) (a : Option A) (ok : menu (some i) a) : {x // P i x} :=
    match a with
    | none => False.elim ok
    | some x => ⟨x,ok⟩
  exact ⟨fun i => (decode i _ (h (some i))).val,fun i => (decode i _ (h (some i))).property⟩

end Core3.ChoiceBoundary

#print axioms Core3.ChoiceBoundary.extraction_implies_choice
