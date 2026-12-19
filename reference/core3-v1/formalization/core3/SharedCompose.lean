import Terminal

namespace SourceOracle
open Core3 (Moore)

/-- One peer acts at a time; the other peer's local state is unchanged. -/
def sharedComposeSource (src₁ : Source (G × S₁) A₁ O₁)
    (src₂ : Source (G × S₂) A₂ O₂) :
    Source (G × S₁ × S₂) (A₁ ⊕ A₂) (O₁ ⊕ O₂) where
  step s a o t := match a, o with
    | .inl a, .inl o => src₁.step (s.1, s.2.1) a o (t.1, t.2.1) ∧ t.2.2 = s.2.2
    | .inr a, .inr o => src₂.step (s.1, s.2.2) a o (t.1, t.2.2) ∧ t.2.1 = s.2.1
    | _, _ => False
  permitted s a := match a with
    | .inl a => src₁.permitted (s.1, s.2.1) a
    | .inr a => src₂.permitted (s.1, s.2.2) a

def sharedComposeEnum (e₁ : Enumeration (G × S₁) A₁ O₁)
    (e₂ : Enumeration (G × S₂) A₂ O₂) :
    Enumeration (G × S₁ × S₂) (A₁ ⊕ A₂) (O₁ ⊕ O₂) where
  successors s a := match a with
    | .inl a => (e₁.successors (s.1, s.2.1) a).map fun (o, g, l) =>
        (.inl o, (g, l, s.2.2))
    | .inr a => (e₂.successors (s.1, s.2.2) a).map fun (o, g, l) =>
        (.inr o, (g, s.2.1, l))
  permitted s a := match a with
    | .inl a => e₁.permitted (s.1, s.2.1) a
    | .inr a => e₂.permitted (s.1, s.2.2) a

def sharedComposeTermSource (src₁ : Source (G × S₁) A₁ O₁)
    (src₂ : Source (G × S₂) A₂ O₂) (terminal : G × S₁ × S₂ → D → Prop) :
    TermSource (G × S₁ × S₂) (A₁ ⊕ A₂) (O₁ ⊕ O₂) D where
  toSource := sharedComposeSource src₁ src₂
  terminal := terminal

def sharedComposeTermEnum (e₁ : Enumeration (G × S₁) A₁ O₁)
    (e₂ : Enumeration (G × S₂) A₂ O₂) (terminal : G × S₁ × S₂ → D → Bool) :
    TermEnum (G × S₁ × S₂) (A₁ ⊕ A₂) (O₁ ⊕ O₂) D where
  toEnumeration := sharedComposeEnum e₁ e₂
  terminal := terminal

theorem sharedCompose_corresponds {src₁ : Source (G × S₁) A₁ O₁}
    {src₂ : Source (G × S₂) A₂ O₂} {e₁ : Enumeration (G × S₁) A₁ O₁}
    {e₂ : Enumeration (G × S₂) A₂ O₂}
    (h₁ : Corresponds src₁ e₁) (h₂ : Corresponds src₂ e₂) :
    Corresponds (sharedComposeSource src₁ src₂) (sharedComposeEnum e₁ e₂) := by
  constructor
  · rintro ⟨g, l₁, l₂⟩ a o ⟨g', l₁', l₂'⟩
    cases a with
    | inl a =>
      cases o with
      | inl o =>
        simp only [sharedComposeEnum, sharedComposeSource, List.mem_map, Prod.mk.injEq,
          Sum.inl.injEq]
        constructor
        · rintro ⟨⟨o', ⟨g'', l''⟩⟩, hm, ho, hg, hl, hs⟩
          dsimp only at ho hg hl
          subst o'; subst g''; subst l''
          exact ⟨(h₁.1 _ _ _ _).mp hm, hs.symm⟩
        · rintro ⟨he, hs⟩
          subst l₂'
          exact ⟨(o, g', l₁'), (h₁.1 _ _ _ _).mpr he, rfl, rfl, rfl, rfl⟩
      | inr o => simp [sharedComposeEnum, sharedComposeSource]
    | inr a =>
      cases o with
      | inl o => simp [sharedComposeEnum, sharedComposeSource]
      | inr o =>
        simp only [sharedComposeEnum, sharedComposeSource, List.mem_map, Prod.mk.injEq,
          Sum.inr.injEq]
        constructor
        · rintro ⟨⟨o', ⟨g'', l''⟩⟩, hm, ho, hg, hs, hl⟩
          dsimp only at ho hg hl
          subst o'; subst g''; subst l''
          exact ⟨(h₂.1 _ _ _ _).mp hm, hs.symm⟩
        · rintro ⟨he, hs⟩
          subst l₁'
          exact ⟨(o, g', l₂'), (h₂.1 _ _ _ _).mpr he, rfl, rfl, rfl, rfl⟩
  · intro s a
    cases a with
    | inl a => exact h₁.2 _ _
    | inr a => exact h₂.2 _ _

theorem sharedCompose_termCorresponds {src₁ : Source (G × S₁) A₁ O₁}
    {src₂ : Source (G × S₂) A₂ O₂} {e₁ : Enumeration (G × S₁) A₁ O₁}
    {e₂ : Enumeration (G × S₂) A₂ O₂} {terminal : G × S₁ × S₂ → D → Prop}
    {test : G × S₁ × S₂ → D → Bool}
    (h₁ : Corresponds src₁ e₁) (h₂ : Corresponds src₂ e₂)
    (truth : ∀ s d, test s d = true ↔ terminal s d) :
    TermCorresponds (sharedComposeTermSource src₁ src₂ terminal)
      (sharedComposeTermEnum e₁ e₂ test) :=
  ⟨sharedCompose_corresponds h₁ h₂, truth⟩

theorem sharedCompose_ready_inl (src₁ : Source (G × S₁) A₁ O₁)
    (src₂ : Source (G × S₂) A₂ O₂) (g : G) (s₁ : S₁) (s₂ : S₂) (a : A₁) :
    Ready (sharedComposeSource src₁ src₂) (g, s₁, s₂) (.inl a) ↔
      Ready src₁ (g, s₁) a := by
  constructor
  · rintro ⟨hp, o, ⟨g', s₁', s₂'⟩, edge⟩
    cases o with
    | inl o => exact ⟨hp, o, (g', s₁'), edge.1⟩
    | inr o => exact False.elim edge
  · rintro ⟨hp, o, ⟨g', s₁'⟩, edge⟩
    exact ⟨hp, .inl o, (g', s₁', s₂), edge, rfl⟩

theorem sharedCompose_ready_inr (src₁ : Source (G × S₁) A₁ O₁)
    (src₂ : Source (G × S₂) A₂ O₂) (g : G) (s₁ : S₁) (s₂ : S₂) (a : A₂) :
    Ready (sharedComposeSource src₁ src₂) (g, s₁, s₂) (.inr a) ↔
      Ready src₂ (g, s₂) a := by
  constructor
  · rintro ⟨hp, o, ⟨g', s₁', s₂'⟩, edge⟩
    cases o with
    | inl o => exact False.elim edge
    | inr o => exact ⟨hp, o, (g', s₂'), edge.1⟩
  · rintro ⟨hp, o, ⟨g', s₂'⟩, edge⟩
    exact ⟨hp, .inr o, (g', s₁, s₂'), edge, rfl⟩

/-- Local preservation alone is insufficient: each peer must also preserve the
other's invariant when both invariants and the shared invariant hold. -/
structure RelyGuarantee (src₁ : Source (G × S₁) A₁ O₁)
    (src₂ : Source (G × S₂) A₂ O₂) (J : G → Prop)
    (I₁ : G → S₁ → Prop) (I₂ : G → S₂ → Prop) : Prop where
  pres₁ : ∀ g s a o g' s', J g → I₁ g s → src₁.step (g,s) a o (g',s') →
    J g' ∧ I₁ g' s'
  pres₂ : ∀ g s a o g' s', J g → I₂ g s → src₂.step (g,s) a o (g',s') →
    J g' ∧ I₂ g' s'
  stab₁₂ : ∀ g s₁ s₂ a o g' s₁', J g → I₁ g s₁ → I₂ g s₂ →
    src₁.step (g,s₁) a o (g',s₁') → I₂ g' s₂
  stab₂₁ : ∀ g s₁ s₂ a o g' s₂', J g → I₁ g s₁ → I₂ g s₂ →
    src₂.step (g,s₂) a o (g',s₂') → I₁ g' s₁

theorem sharedCompose_relyGuarantee_step {src₁ : Source (G × S₁) A₁ O₁}
    {src₂ : Source (G × S₂) A₂ O₂} {J : G → Prop}
    {I₁ : G → S₁ → Prop} {I₂ : G → S₂ → Prop}
    (rg : RelyGuarantee src₁ src₂ J I₁ I₂) {s t a o}
    (init : J s.1 ∧ I₁ s.1 s.2.1 ∧ I₂ s.1 s.2.2)
    (edge : (sharedComposeSource src₁ src₂).step s a o t) :
    J t.1 ∧ I₁ t.1 t.2.1 ∧ I₂ t.1 t.2.2 := by
  rcases s with ⟨g, s₁, s₂⟩
  rcases t with ⟨g', t₁, t₂⟩
  rcases init with ⟨hj, h₁, h₂⟩
  cases a with
  | inl a =>
    cases o with
    | inl o =>
      change src₁.step (g,s₁) a o (g',t₁) ∧ t₂ = s₂ at edge
      rcases edge with ⟨he, rfl⟩
      obtain ⟨hj', h₁'⟩ := rg.pres₁ _ _ _ _ _ _ hj h₁ he
      exact ⟨hj', h₁', rg.stab₁₂ _ _ _ _ _ _ _ hj h₁ h₂ he⟩
    | inr o => exact False.elim edge
  | inr a =>
    cases o with
    | inl o => exact False.elim edge
    | inr o =>
      change src₂.step (g,s₂) a o (g',t₂) ∧ t₁ = s₁ at edge
      rcases edge with ⟨he, rfl⟩
      obtain ⟨hj', h₂'⟩ := rg.pres₂ _ _ _ _ _ _ hj h₂ he
      exact ⟨hj', rg.stab₂₁ _ _ _ _ _ _ _ hj h₁ h₂ he, h₂'⟩

theorem sharedCompose_relyGuarantee_path {src₁ : Source (G × S₁) A₁ O₁}
    {src₂ : Source (G × S₂) A₂ O₂} {J : G → Prop}
    {I₁ : G → S₁ → Prop} {I₂ : G → S₂ → Prop}
    (rg : RelyGuarantee src₁ src₂ J I₁ I₂) {ctl : Moore (A₁ ⊕ A₂) (O₁ ⊕ O₂) M}
    {n s m t q} (path : Path (sharedComposeSource src₁ src₂) ctl n s m t q)
    (init : J s.1 ∧ I₁ s.1 s.2.1 ∧ I₂ s.1 s.2.2) :
    J t.1 ∧ I₁ t.1 t.2.1 ∧ I₂ t.1 t.2.2 := by
  induction path with
  | here => exact init
  | next edge rest ih => exact ih (sharedCompose_relyGuarantee_step rg init edge)

theorem sharedCompose_relyGuarantee_terminalPath {src₁ : Source (G × S₁) A₁ O₁}
    {src₂ : Source (G × S₂) A₂ O₂} {J : G → Prop}
    {I₁ : G → S₁ → Prop} {I₂ : G → S₂ → Prop} {terminal : G × S₁ × S₂ → D → Prop}
    (rg : RelyGuarantee src₁ src₂ J I₁ I₂)
    {ctl : Moore (Action (A₁ ⊕ A₂) D) (O₁ ⊕ O₂) M} {n s m t q}
    (path : TerminalPath (sharedComposeTermSource src₁ src₂ terminal) ctl n s m t q)
    (init : J s.1 ∧ I₁ s.1 s.2.1 ∧ I₂ s.1 s.2.2) :
    J t.1 ∧ I₁ t.1 t.2.1 ∧ I₂ t.1 t.2.2 := by
  induction path with
  | here => exact init
  | next hm edge rest ih => exact ih (sharedCompose_relyGuarantee_step rg init edge)

namespace Instability

def left : Source (Nat × Bool) Unit Unit where
  step s _ _ t := s.1 = 1 ∧ t = (s.1, true)
  permitted _ _ := True

def right : Source (Nat × Bool) Unit Unit where
  step s _ _ t := s.1 = 1 ∧ t = (0, true)
  permitted _ _ := True

def J (g : Nat) : Prop := g ≤ 1
def I₁ (g : Nat) (b : Bool) : Prop := b = true → g = 1
def I₂ (g : Nat) (b : Bool) : Prop := b = true → g = 0

def controller : Moore (Unit ⊕ Unit) (Unit ⊕ Unit) Bool where
  move b := if b then .inr () else .inl ()
  update _ _ := true

theorem left_pres : ∀ g s a o g' s', J g → I₁ g s →
    left.step (g,s) a o (g',s') → J g' ∧ I₁ g' s' := by
  intro g s a o g' s' hj hi ⟨hg, he⟩
  cases he
  exact ⟨hj, fun _ => hg⟩

theorem right_pres : ∀ g s a o g' s', J g → I₂ g s →
    right.step (g,s) a o (g',s') → J g' ∧ I₂ g' s' := by
  intro g s a o g' s' hj hi ⟨hg, he⟩
  cases he
  exact ⟨Nat.zero_le _, fun _ => rfl⟩

end Instability

/-- Both actors preserve their own invariant, yet an actual two-edge prefix
violates the joint invariant because the right actor destabilizes the left. -/
theorem instability_breaks_joint_invariant :
    (∀ g s a o g' s', Instability.J g → Instability.I₁ g s →
      Instability.left.step (g,s) a o (g',s') → Instability.J g' ∧ Instability.I₁ g' s') ∧
    (∀ g s a o g' s', Instability.J g → Instability.I₂ g s →
      Instability.right.step (g,s) a o (g',s') → Instability.J g' ∧ Instability.I₂ g' s') ∧
    (Instability.J 1 ∧ Instability.I₁ 1 false ∧ Instability.I₂ 1 false) ∧
    Path (sharedComposeSource Instability.left Instability.right) Instability.controller
      2 (1, false, false) false (0, true, true) true ∧
    ¬ (Instability.J 0 ∧ Instability.I₁ 0 true ∧ Instability.I₂ 0 true) := by
  refine ⟨Instability.left_pres, Instability.right_pres, ?_, ?_, ?_⟩
  · simp [Instability.J, Instability.I₁, Instability.I₂]
  · exact .next (t := (1, true, false)) (o := .inl ()) ⟨⟨rfl, rfl⟩, rfl⟩
      (.next (t := (0, true, true)) (o := .inr ()) ⟨⟨rfl, rfl⟩, rfl⟩ (.here 0 _ _))
  · simp [Instability.I₁]

end SourceOracle
