import Coupling
import OracleArena
import ProbabilityProgress

namespace SourceOracle
open Core3 (Arena Coupling Dist GameMap Moore NNQ coupling_expect_le)

/-- Forward readiness and truth, backward matching of every target branch.
The branch witnesses stay in `Prop`; no simultaneous choice of couplings is needed. -/
structure ProbGameMap (e₁ : SegalaEnum S₁ A₁ O₁ D₁) (e₂ : SegalaEnum S₂ A₂ O₂ D₂) where
  R : S₁ → S₂ → Prop
  send : A₁ → A₂
  read : A₁ → O₂ → O₁
  mapDiag : D₁ → D₂
  terminal : ∀ {s t d}, R s t → e₁.terminal s d = true → e₂.terminal t (mapDiag d) = true
  ready : ∀ {s t a}, R s t → e₁.permitted s a = true → e₁.branches s a ≠ [] →
    e₂.permitted t (send a) = true ∧ e₂.branches t (send a) ≠ []
  back : ∀ {s t a}, R s t → e₁.permitted s a = true → e₁.branches s a ≠ [] →
    ∀ d₂ ∈ e₂.branches t (send a), ∃ d₁ ∈ e₁.branches s a,
      Nonempty (Coupling (fun p₁ p₂ => p₁.1 = read a p₂.1 ∧ R p₁.2 p₂.2) d₁ d₂)

end SourceOracle

namespace Core3.Moore
open SourceOracle

/-- Translate the command or report forward and decode the reply at the original command.
A stopped controller receives no reply. The memory carrier is unchanged. -/
def mapActionLens (ctl : Moore (Action A₁ D₁) O₁ M)
    {e₁ : SegalaEnum S₁ A₁ O₁ D₁} {e₂ : SegalaEnum S₂ A₂ O₂ D₂} (f : ProbGameMap e₁ e₂) :
    Moore (Action A₂ D₂) O₂ M where
  move m := match ctl.move m with
    | .cont a => .cont (f.send a)
    | .stop d => .stop (f.mapDiag d)
  update m o := match ctl.move m with
    | .cont a => ctl.update m (f.read a o)
    | .stop _ => m

theorem mapActionLens_move (ctl : Moore (Action A₁ D₁) O₁ M)
    {e₁ : SegalaEnum S₁ A₁ O₁ D₁} {e₂ : SegalaEnum S₂ A₂ O₂ D₂} (f : ProbGameMap e₁ e₂) (m : M) :
    (ctl.mapActionLens f).move m = match ctl.move m with
      | .cont a => .cont (f.send a)
      | .stop d => .stop (f.mapDiag d) := rfl

theorem mapActionLens_update_cont {ctl : Moore (Action A₁ D₁) O₁ M}
    {e₁ : SegalaEnum S₁ A₁ O₁ D₁} {e₂ : SegalaEnum S₂ A₂ O₂ D₂} (f : ProbGameMap e₁ e₂)
    {m : M} {a : A₁} (hm : ctl.move m = .cont a) (o : O₂) :
    (ctl.mapActionLens f).update m o = ctl.update m (f.read a o) := by
  simp only [mapActionLens, hm]

end Core3.Moore

namespace SourceOracle
open Core3 (Arena Coupling Dist GameMap Moore NNQ coupling_expect_le)

/-- The worst-case payoff can only increase in the target. -/
theorem probGameMap_le {e₁ : SegalaEnum S₁ A₁ O₁ D₁} {e₂ : SegalaEnum S₂ A₂ O₂ D₂}
    (f : ProbGameMap e₁ e₂) (payoff₁ : D₁ → NNQ) (payoff₂ : D₂ → NNQ)
    (pay : ∀ d, payoff₁ d ≤ payoff₂ (f.mapDiag d)) (ctl : Moore (Action A₁ D₁) O₁ M)
    (k : Nat) {s : S₁} {t : S₂} (rel : f.R s t) (m : M) :
    probReachesPayoff payoff₁ e₁ ctl k s m ≤
      probReachesPayoff payoff₂ e₂ (ctl.mapActionLens f) k t m := by
  have stop_le {s t} (hr : f.R s t) (d : D₁) : stopValue payoff₁ e₁ s d ≤
      stopValue payoff₂ e₂ t (f.mapDiag d) := by
    unfold stopValue
    split
    · rename_i ht
      rw [ite_eq_left (f.terminal hr ht)]
      exact pay d
    · exact NNQ.zero_le _
  induction k generalizing s t m with
  | zero =>
    cases hm : ctl.move m <;> simp only [probReachesPayoff, Moore.mapActionLens, hm]
    · exact NNQ.le_refl _
    · exact stop_le rel _
  | succ k ih =>
    cases hm : ctl.move m with
    | stop d =>
      simp only [probReachesPayoff, Moore.mapActionLens, hm]
      exact stop_le rel d
    | cont a =>
      simp only [probReachesPayoff, Moore.mapActionLens, hm]
      by_cases hp : e₁.permitted s a = true
      · rw [ite_eq_left hp]
        by_cases hn : e₁.branches s a = []
        · rw [hn]
          exact NNQ.zero_le _
        · obtain ⟨hq,hne⟩ := f.ready rel hp hn
          rw [ite_eq_left hq]
          apply (le_branchMin_iff _ hne _).mpr
          intro d₂ hd₂
          obtain ⟨d₁,hd₁,⟨γ⟩⟩ := f.back rel hp hn d₂ hd₂
          apply NNQ.le_trans (branchMin_le _ hd₁)
          apply coupling_expect_le γ
          rintro ⟨o,u⟩ ⟨p,v⟩ ⟨ho,hr⟩
          change o = f.read a p at ho
          subst o
          exact ih hr _
      · rw [ite_eq_right hp]
        exact NNQ.zero_le _

theorem probGameMap_from_le {e₁ : SegalaEnum S₁ A₁ O₁ D₁} {e₂ : SegalaEnum S₂ A₂ O₂ D₂}
    (f : ProbGameMap e₁ e₂) {init₁ : Dist S₁} {init₂ : Dist S₂} (γ₀ : Coupling f.R init₁ init₂)
    (payoff₁ : D₁ → NNQ) (payoff₂ : D₂ → NNQ) (pay : ∀ d, payoff₁ d ≤ payoff₂ (f.mapDiag d))
    (ctl : Moore (Action A₁ D₁) O₁ M) (k : Nat) (m : M) :
    probReachesPayoffFrom init₁ payoff₁ e₁ ctl k m ≤
      probReachesPayoffFrom init₂ payoff₂ e₂ (ctl.mapActionLens f) k m :=
  coupling_expect_le γ₀ fun _ _ hr => probGameMap_le f payoff₁ payoff₂ pay ctl k hr m

/-- Identity couples each branch with itself on the diagonal. -/
def ProbGameMap.id (e : SegalaEnum S A O D) : ProbGameMap e e where
  R := Eq
  send a := a
  read _ o := o
  mapDiag d := d
  terminal := by rintro _ _ _ rfl h; exact h
  ready := by rintro _ _ _ rfl hp hn; exact ⟨hp,hn⟩
  back := by
    rintro _ _ _ rfl _ _ d hd
    refine ⟨d,hd,⟨{ Coupling.refl d with supp := ?_ }⟩⟩
    intro p hp
    obtain ⟨q,_,rfl⟩ := Dist.mem_support_map.mp hp
    exact ⟨rfl,rfl⟩

/-- Identity at the physical and report interfaces. -/
def ProbGameMap.IdentityLens {e₁ : SegalaEnum S₁ A O D} {e₂ : SegalaEnum S₂ A O D}
    (f : ProbGameMap e₁ e₂) : Prop :=
  (∀ a, f.send a = a) ∧ (∀ a o, f.read a o = o) ∧ (∀ d, f.mapDiag d = d)

/-- An identity lens does not change any value, even if the original controller
specified a fictitious update after a stop. -/
theorem probReachesPayoff_identityLens {e₁ : SegalaEnum S₁ A O D} {e₂ : SegalaEnum S₂ A O D}
    {f : ProbGameMap e₁ e₂} (identity : f.IdentityLens) (payoff : D → NNQ)
    (ctl : Moore (Action A D) O M) (k : Nat) (t : S₂) (m : M) :
    probReachesPayoff payoff e₂ (ctl.mapActionLens f) k t m = probReachesPayoff payoff e₂ ctl k t m := by
  obtain ⟨send,read,diag⟩ := identity
  induction k generalizing t m with
  | zero => cases hm : ctl.move m <;> simp only [probReachesPayoff, Moore.mapActionLens_move, hm, diag]
  | succ k ih =>
    cases hm : ctl.move m with
    | stop d => simp only [probReachesPayoff, Moore.mapActionLens_move, hm, diag]
    | cont a =>
      simp only [probReachesPayoff, Moore.mapActionLens_move, Moore.mapActionLens_update_cont f hm,
        hm, send, read, ih]

theorem probReachesPayoffFrom_identityLens {e₁ : SegalaEnum S₁ A O D} {e₂ : SegalaEnum S₂ A O D}
    {f : ProbGameMap e₁ e₂} (identity : f.IdentityLens) (init : Dist S₂) (payoff : D → NNQ)
    (ctl : Moore (Action A D) O M) (k : Nat) (m : M) :
    probReachesPayoffFrom init payoff e₂ (ctl.mapActionLens f) k m =
      probReachesPayoffFrom init payoff e₂ ctl k m := by
  unfold probReachesPayoffFrom
  congr 1
  funext t
  exact probReachesPayoff_identityLens identity payoff ctl k t m

private theorem support_ready {e : SegalaEnum S A O D} {s : S} {a : A} :
    Arena.Ready e.toTermEnum.toEnumeration.arena s a ↔
      e.permitted s a = true ∧ e.branches s a ≠ [] := by
  constructor
  · rintro ⟨hp,o,t,edge⟩
    obtain ⟨d,hd,_⟩ := SegalaEnum.mem_successors.mp edge
    exact ⟨hp, fun hn => by rw [hn] at hd; cases hd⟩
  · rintro ⟨hp,hn⟩
    cases h : e.branches s a with
    | nil => exact False.elim (hn h)
    | cons d ds =>
      obtain ⟨⟨o,t⟩,hz⟩ := d.exists_mem_support
      exact ⟨hp,o,t,SegalaEnum.mem_successors.mpr ⟨d,h ▸ List.mem_cons_self,hz⟩⟩

/-- Forget weights and terminal truth; retain the paired physical transitions. -/
def ProbGameMap.toGameMap {S₁ S₂ : Type u} {A₁ A₂ : Type v} {O₁ O₂ : Type w}
    {D₁ : Type x} {D₂ : Type y} {e₁ : SegalaEnum S₁ A₁ O₁ D₁} {e₂ : SegalaEnum S₂ A₂ O₂ D₂}
    (f : ProbGameMap e₁ e₂) : GameMap e₁.toTermEnum.toEnumeration.arena e₂.toTermEnum.toEnumeration.arena where
  R := {p | f.R p.1 p.2}
  send := f.send
  read := f.read
  valid_dom _ := ⟨trivial,trivial⟩
  ready hr h :=
    let ⟨hp,hn⟩ := support_ready.mp h
    support_ready.mpr (f.ready hr hp hn)
  back := by
    intro s t a o v hr hs he
    obtain ⟨hp,hn⟩ := support_ready.mp hs
    obtain ⟨d₂,hd₂,hy⟩ := SegalaEnum.mem_successors.mp he
    obtain ⟨d₁,hd₁,⟨γ⟩⟩ := f.back hr hp hn d₂ hd₂
    obtain ⟨⟨p,u⟩,hx,⟨ho,hrel⟩⟩ := γ.right_support hy
    change p = f.read a o at ho
    subst p
    exact ⟨u, SegalaEnum.mem_successors.mpr ⟨d₁,hd₁,hx⟩, hrel⟩

private theorem dirac_ready {e : TermEnum S A O D} {s : S} {a : A} :
    Arena.Ready e.toEnumeration.arena s a ↔
      e.permitted s a = true ∧ (SegalaEnum.ofTermEnum e).branches s a ≠ [] := by
  constructor
  · rintro ⟨hp,o,t,he⟩
    have hx : Dist.pure (o,t) ∈ (SegalaEnum.ofTermEnum e).branches s a :=
      List.mem_map.mpr ⟨(o,t),he,rfl⟩
    exact ⟨hp, fun hn => by rw [hn] at hx; cases hx⟩
  · rintro ⟨hp,hn⟩
    cases h : e.successors s a with
    | nil => exact False.elim (hn (congrArg (List.map Dist.pure) h))
    | cons p ps =>
      refine ⟨hp,p.1,p.2,?_⟩
      change p ∈ e.successors s a
      rw [h]
      exact List.mem_cons_self

/-- Lift physical `GameMap` data along the Dirac embedding. Terminal truth is
not part of `GameMap`, so its preservation is a separate obligation. -/
def ProbGameMap.ofGameMap {S₁ S₂ : Type u} {A₁ A₂ : Type v} {O₁ O₂ : Type w}
    {D₁ : Type x} {D₂ : Type y} {e₁ : TermEnum S₁ A₁ O₁ D₁} {e₂ : TermEnum S₂ A₂ O₂ D₂}
    (f : GameMap e₁.toEnumeration.arena e₂.toEnumeration.arena) (mapDiag : D₁ → D₂)
    (terminal : ∀ {s t d}, (s,t) ∈ f.R → e₁.terminal s d = true → e₂.terminal t (mapDiag d) = true) :
    ProbGameMap (SegalaEnum.ofTermEnum e₁) (SegalaEnum.ofTermEnum e₂) where
  R s t := (s,t) ∈ f.R
  send := f.send
  read := f.read
  mapDiag := mapDiag
  terminal := terminal
  ready hr hp hn := dirac_ready.mp (f.ready hr (dirac_ready.mpr ⟨hp,hn⟩))
  back := by
    intro s t a hr hp hn d₂ hd₂
    obtain ⟨⟨o,v⟩,he,rfl⟩ := List.mem_map.mp hd₂
    obtain ⟨u,hu,hrel⟩ := f.back hr (dirac_ready.mpr ⟨hp,hn⟩) he
    exact ⟨Dist.pure (f.read a o,u),List.mem_map.mpr ⟨_,hu,rfl⟩,⟨Coupling.pure ⟨rfl,hrel⟩⟩⟩

private theorem forgetDiracRows (e : TermEnum S A O D) :
    (SegalaEnum.ofTermEnum e).toTermEnum.toEnumeration = e.toEnumeration := by
  cases e with
  | mk en truth =>
    cases en with
    | mk rows permitted =>
      apply congrArg (fun rs => Enumeration.mk rs permitted)
      funext s a
      change ((rows s a).map Dist.pure).flatMap Dist.support = rows s a
      induction rows s a with
      | nil => rfl
      | cons p ps ih =>
        change p :: (ps.map Dist.pure).flatMap Dist.support = p :: ps
        exact congrArg (List.cons p) ih

private theorem sameMap
    {S₁ S₂ : Type u} {A₁ A₂ : Type v} {O₁ O₂ : Type w}
    {l l' : Enumeration S₁ A₁ O₁} {r r' : Enumeration S₂ A₂ O₂}
    (hl : l' = l) (hr : r' = r)
    {f : GameMap l.arena r.arena} {g : GameMap l'.arena r'.arena}
    (rel : g.R = f.R) (send : g.send = f.send) (read : g.read = f.read) : HEq g f := by
  subst l' r'
  exact heq_of_eq (GameMap.ext rel send read)

/-- Lifting and forgetting recover the original map after identifying the
two physical arena presentations. -/
theorem ProbGameMap.ofGameMap_toGameMap
    {S₁ S₂ : Type u} {A₁ A₂ : Type v} {O₁ O₂ : Type w}
    {D₁ : Type x} {D₂ : Type y} {e₁ : TermEnum S₁ A₁ O₁ D₁} {e₂ : TermEnum S₂ A₂ O₂ D₂}
    (f : GameMap e₁.toEnumeration.arena e₂.toEnumeration.arena) (mapDiag : D₁ → D₂)
    (truth : ∀ {s t d}, (s,t) ∈ f.R → e₁.terminal s d = true → e₂.terminal t (mapDiag d) = true) :
    HEq (ProbGameMap.ofGameMap f mapDiag truth).toGameMap f :=
  sameMap (forgetDiracRows e₁) (forgetDiracRows e₂) rfl rfl rfl

private def truthOnly (truth : Bool) : TermEnum Unit Unit Unit Unit where
  successors _ _ := []
  permitted _ _ := false
  terminal _ _ := truth

/-- A physical map alone cannot recover the terminal contract, even on Dirac rows. -/
theorem dirac_lift_requires_terminal :
    (∃ f : GameMap (truthOnly true).toEnumeration.arena (truthOnly false).toEnumeration.arena,
      ((),()) ∈ f.R) ∧
    ¬ (∃ f : ProbGameMap (SegalaEnum.ofTermEnum (truthOnly true))
        (SegalaEnum.ofTermEnum (truthOnly false)), f.R () ()) := by
  refine ⟨⟨GameMap.identity _, rfl, trivial⟩, ?_⟩
  rintro ⟨f,hr⟩
  cases f.terminal (d := ()) hr rfl

end SourceOracle
