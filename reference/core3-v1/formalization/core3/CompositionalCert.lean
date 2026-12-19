import ProjectedController
import Obligation

namespace SourceOracle
open Core3 (Moore)

/-- A local certificate is closed under its own transitions and under the
other peer's shared-state guarantee. Its memory changes only on own steps. -/
structure LocalSafeCert (src : Source (G × S) A O) (ctl : Moore A O M)
    (cert : (G × S) × M → Prop) (GuarSelf GuarOther : G → G → Prop) : Prop where
  ready : ∀ g s m, cert ((g,s),m) → Ready src (g,s) (ctl.move m)
  step_closed : ∀ g s m o g' s', cert ((g,s),m) →
    src.step (g,s) (ctl.move m) o (g',s') →
    cert ((g',s'),ctl.update m o) ∧ GuarSelf g g'
  stable : ∀ g s m g', cert ((g,s),m) → GuarOther g g' → cert ((g',s),m)

/-- Enumerate only the local certificate, local successor rows and the finite
rely row. No global product state enumeration is performed. -/
def certifyLocalSafe [DecidableEq G] [DecidableEq S] [DecidableEq M]
    (e : Enumeration (G × S) A O) (ctl : Moore A O M)
    (cert : List ((G × S) × M)) (guarOther : G → List G) : Bool :=
  cert.all fun ((g,s),m) =>
    readyTest (e.permitted (g,s) (ctl.move m)) (e.successors (g,s) (ctl.move m)) &&
    (e.successors (g,s) (ctl.move m)).all (fun (o,t) =>
      decide ((t,ctl.update m o) ∈ cert)) &&
    (guarOther g).all (fun g' => decide (((g',s),m) ∈ cert))

theorem certifyLocalSafe_sound [DecidableEq G] [DecidableEq S] [DecidableEq M]
    {src : Source (G × S) A O} {e : Enumeration (G × S) A O}
    (rows : Corresponds src e) {ctl : Moore A O M} {cert guarOther}
    {GuarSelf GuarOther : G → G → Prop}
    (pass : certifyLocalSafe e ctl cert guarOther = true)
    (cover : ∀ g g', GuarOther g g' → g' ∈ guarOther g)
    (guar : ∀ g s m o g' s', ((g,s),m) ∈ cert →
      src.step (g,s) (ctl.move m) o (g',s') → GuarSelf g g') :
    LocalSafeCert src ctl (· ∈ cert) GuarSelf GuarOther := by
  simp only [certifyLocalSafe, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at pass
  constructor
  · intro g s m h
    exact (readyTest_iff rows _ _).mp ((pass ((g,s),m) h).1.1)
  · intro g s m o g' s' h edge
    exact ⟨(pass ((g,s),m) h).1.2 (o,(g',s')) ((rows.1 ..).mpr edge), guar _ _ _ _ _ _ h edge⟩
  · intro g s m g' h hg
    exact (pass ((g,s),m) h).2 g' (cover _ _ hg)

/-- One joint edge preserves both certificates, with no scheduler assumptions. -/
theorem compositional_cert_step
    {src₁ : Source (G × S₁) A₁ O₁} {src₂ : Source (G × S₂) A₂ O₂}
    {ctl₁ : Moore A₁ O₁ M₁} {ctl₂ : Moore A₂ O₂ M₂}
    {c₁ c₂} {R₁ R₂ : G → G → Prop}
    (cert₁ : LocalSafeCert src₁ ctl₁ c₁ R₁ R₂)
    (cert₂ : LocalSafeCert src₂ ctl₂ c₂ R₂ R₁)
    (pub : O₁ ⊕ O₂ → P) (sched : Moore Bool P Ms)
    {s t : G × S₁ × S₂} {m : M₁ × M₂ × Ms} {o}
    (h₁ : c₁ ((s.1,s.2.1),m.1)) (h₂ : c₂ ((s.1,s.2.2),m.2.1))
    (edge : (sharedComposeSource src₁ src₂).step s
      ((publicProjectedController pub ctl₁ ctl₂ sched).move m) o t) :
    let q := (publicProjectedController pub ctl₁ ctl₂ sched).update m o
    c₁ ((t.1,t.2.1),q.1) ∧ c₂ ((t.1,t.2.2),q.2.1) := by
  rcases s with ⟨g,l₁,l₂⟩
  rcases t with ⟨g',t₁,t₂⟩
  cases hs : sched.move m.2.2 with
  | false =>
    cases o with
    | inr o => simp [publicProjectedController, hs, sharedComposeSource] at edge
    | inl o =>
      simp only [publicProjectedController, hs, Bool.false_eq_true, ↓reduceIte, sharedComposeSource] at edge
      obtain ⟨he,rfl⟩ := edge
      obtain ⟨h, hg⟩ := cert₁.step_closed _ _ _ _ _ _ h₁ he
      exact ⟨h, cert₂.stable _ _ _ _ h₂ hg⟩
  | true =>
    cases o with
    | inl o => simp [publicProjectedController, hs, sharedComposeSource] at edge
    | inr o =>
      simp only [publicProjectedController, hs, ↓reduceIte, sharedComposeSource] at edge
      obtain ⟨he,rfl⟩ := edge
      obtain ⟨h, hg⟩ := cert₂.step_closed _ _ _ _ _ _ h₂ he
      exact ⟨cert₁.stable _ _ _ _ h₁ hg, h⟩

theorem compositional_cert_path
    {src₁ : Source (G × S₁) A₁ O₁} {src₂ : Source (G × S₂) A₂ O₂}
    {ctl₁ : Moore A₁ O₁ M₁} {ctl₂ : Moore A₂ O₂ M₂}
    {c₁ c₂} {R₁ R₂ : G → G → Prop}
    (cert₁ : LocalSafeCert src₁ ctl₁ c₁ R₁ R₂)
    (cert₂ : LocalSafeCert src₂ ctl₂ c₂ R₂ R₁)
    (pub : O₁ ⊕ O₂ → P) (sched : Moore Bool P Ms)
    {n s m t q} (path : Path (sharedComposeSource src₁ src₂)
      (publicProjectedController pub ctl₁ ctl₂ sched) n s m t q)
    (h₁ : c₁ ((s.1,s.2.1),m.1)) (h₂ : c₂ ((s.1,s.2.2),m.2.1)) :
    c₁ ((t.1,t.2.1),q.1) ∧ c₂ ((t.1,t.2.2),q.2.1) := by
  induction path with
  | here => exact ⟨h₁,h₂⟩
  | next edge tail ih =>
    obtain ⟨h₁',h₂'⟩ := compositional_cert_step cert₁ cert₂ pub sched h₁ h₂ edge
    exact ih h₁' h₂'

theorem compositional_safety_sound
    {src₁ : Source (G × S₁) A₁ O₁} {src₂ : Source (G × S₂) A₂ O₂}
    {ctl₁ : Moore A₁ O₁ M₁} {ctl₂ : Moore A₂ O₂ M₂}
    {c₁ c₂} {R₁ R₂ : G → G → Prop}
    (cert₁ : LocalSafeCert src₁ ctl₁ c₁ R₁ R₂)
    (cert₂ : LocalSafeCert src₂ ctl₂ c₂ R₂ R₁)
    (pub : O₁ ⊕ O₂ → P) (sched : Moore Bool P Ms)
    {s : G × S₁ × S₂} {m : M₁ × M₂ × Ms}
    (h₁ : c₁ ((s.1,s.2.1),m.1)) (h₂ : c₂ ((s.1,s.2.2),m.2.1)) (n : Nat) :
    Safe (sharedComposeSource src₁ src₂) (publicProjectedController pub ctl₁ ctl₂ sched) n s m := by
  intro t q path
  obtain ⟨a,b⟩ := compositional_cert_path cert₁ cert₂ pub sched path h₁ h₂
  rcases t with ⟨g,l₁,l₂⟩
  cases hs : sched.move q.2.2 with
  | false =>
    simpa only [publicProjectedController, hs, Bool.false_eq_true, ↓reduceIte] using
      (sharedCompose_ready_inl src₁ src₂ g l₁ l₂ (ctl₁.move q.1)).mpr (cert₁.ready _ _ _ a)
  | true =>
    simpa only [publicProjectedController, hs, ↓reduceIte] using
      (sharedCompose_ready_inr src₁ src₂ g l₁ l₂ (ctl₂.move q.2.1)).mpr (cert₂.ready _ _ _ b)

/-- The other peer need only preserve the local rank, never decrease it. -/
structure NonCircularLocalObligation
    (src : Source (G × S) A O) (ctl : Moore A O M)
    (cert : (G × S) × M → Prop) (R : G → G → Prop)
    (discharged : G × S → Prop) (supply : G × S → A → O → G × S → Prop)
    (rank : (G × S) × M → Nat) : Prop where
  positive : ∀ g s m, cert ((g,s),m) → ¬ discharged (g,s) → 0 < rank ((g,s),m)
  own_supplied : ∀ g s m o g' s', cert ((g,s),m) → ¬ discharged (g,s) →
    src.step (g,s) (ctl.move m) o (g',s') → supply (g,s) (ctl.move m) o (g',s') →
    rank ((g',s'),ctl.update m o) < rank ((g,s),m)
  own_unsupplied : ∀ g s m o g' s', cert ((g,s),m) → ¬ discharged (g,s) →
    src.step (g,s) (ctl.move m) o (g',s') → ¬ supply (g,s) (ctl.move m) o (g',s') →
    rank ((g',s'),ctl.update m o) ≤ rank ((g,s),m)
  other : ∀ g s m g', cert ((g,s),m) → ¬ discharged (g,s) → R g g' →
    rank ((g',s),m) ≤ rank ((g,s),m)

/-- Check only the selected local successor rows and the shared rely row.
Readiness and closure are checked separately by `certifyLocalSafe`. -/
def certifyLocalObligation (e : Enumeration (G × S) A O) (ctl : Moore A O M)
    (cert : List ((G × S) × M)) (guarOther : G → List G)
    (dischargedB : G × S → Bool) (supplyB : G × S → A → O → G × S → Bool)
    (rank : (G × S) × M → Nat) : Bool :=
  cert.all fun ((g,s),m) =>
    if dischargedB (g,s) then true else
      let r := rank ((g,s),m)
      let a := ctl.move m
      decide (0 < r) &&
      (e.successors (g,s) a).all (fun (o,t) =>
        if supplyB (g,s) a o t then decide (rank (t,ctl.update m o) < r)
        else decide (rank (t,ctl.update m o) ≤ r)) &&
      (guarOther g).all (fun g' => decide (rank ((g',s),m) ≤ r))

theorem certifyLocalObligation_sound
    {src : Source (G × S) A O} {e : Enumeration (G × S) A O}
    (rows : Corresponds src e) {ctl : Moore A O M} {cert guarOther}
    {R : G → G → Prop} {discharged supply dischargedB supplyB rank}
    (pass : certifyLocalObligation e ctl cert guarOther dischargedB supplyB rank = true)
    (cover : ∀ g g', R g g' → g' ∈ guarOther g)
    (hD : ∀ s, dischargedB s = true ↔ discharged s)
    (hS : ∀ s a o t, supplyB s a o t = true ↔ supply s a o t) :
    NonCircularLocalObligation src ctl (· ∈ cert) R discharged supply rank := by
  have localRows g s m (h : ((g,s),m) ∈ cert) (avoid : ¬ discharged (g,s)) := by
    have row := List.all_eq_true.mp pass ((g,s),m) h
    have hd := Bool.eq_false_iff.mpr (fun h => avoid ((hD _).mp h))
    simpa only [hd, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] using row
  constructor
  · intro g s m h avoid
    exact (localRows g s m h avoid).1.1
  · intro g s m o g' s' h avoid edge supplied
    have test := (localRows g s m h avoid).1.2 (o,(g',s')) ((rows.1 ..).mpr edge)
    simpa only [(hS ..).mpr supplied, ↓reduceIte, decide_eq_true_eq] using test
  · intro g s m o g' s' h avoid edge unsupplied
    have test := (localRows g s m h avoid).1.2 (o,(g',s')) ((rows.1 ..).mpr edge)
    have hs := Bool.eq_false_iff.mpr (fun h => unsupplied ((hS ..).mp h))
    simpa only [hs, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using test
  · intro g s m g' h avoid hr
    exact (localRows g s m h avoid).2 g' (cover _ _ hr)

/-- Only left edges are attributed to left supply. -/
def leftSupply (supply : G × S₁ → A₁ → O₁ → G × S₁ → Prop) :
    G × S₁ × S₂ → A₁ ⊕ A₂ → O₁ ⊕ O₂ → G × S₁ × S₂ → Prop
  | s, .inl a, .inl o, t => supply (s.1,s.2.1) a o (t.1,t.2.1)
  | _, _, _, _ => False

private def termSchedule (sched : Moore (Action Bool D) P Ms) : Moore Bool P Ms where
  move m := match sched.move m with
    | .cont b => b
    | .stop _ => false
  update := sched.update

private theorem termSchedule_move (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) P Ms) (m : M₁ × M₂ × Ms) (a : A₁ ⊕ A₂)
    (h : (publicProjectedTermController pub ctl₁ ctl₂ sched).move m = .cont a) :
    (publicProjectedController pub ctl₁ ctl₂ (termSchedule sched)).move m = a := by
  cases hs : sched.move m.2.2 with
  | stop d => simp [publicProjectedTermController, hs] at h
  | cont b =>
    cases b <;> simp [publicProjectedTermController, publicProjectedController, termSchedule, hs] at h ⊢ <;>
      exact h

/-- Rank accounting for one actual composed edge. -/
theorem compositional_rank_step
    {src₁ : Source (G × S₁) A₁ O₁} {src₂ : Source (G × S₂) A₂ O₂}
    {ctl₁ : Moore A₁ O₁ M₁} {ctl₂ : Moore A₂ O₂ M₂}
    {c₁ c₂} {R₁ R₂ : G → G → Prop} {discharged supply rank}
    (_cert₁ : LocalSafeCert src₁ ctl₁ c₁ R₁ R₂)
    (cert₂ : LocalSafeCert src₂ ctl₂ c₂ R₂ R₁)
    (obl : NonCircularLocalObligation src₁ ctl₁ c₁ R₂ discharged supply rank)
    (pub : O₁ ⊕ O₂ → P) (sched : Moore Bool P Ms)
    {s t : G × S₁ × S₂} {m : M₁ × M₂ × Ms} {o}
    (h₁ : c₁ ((s.1,s.2.1),m.1)) (h₂ : c₂ ((s.1,s.2.2),m.2.1))
    (avoid : ¬ discharged (s.1,s.2.1))
    (edge : (sharedComposeSource src₁ src₂).step s
      ((publicProjectedController pub ctl₁ ctl₂ sched).move m) o t) :
    let a := (publicProjectedController pub ctl₁ ctl₂ sched).move m
    let q := (publicProjectedController pub ctl₁ ctl₂ sched).update m o
    (leftSupply supply s a o t →
      rank ((t.1,t.2.1),q.1) < rank ((s.1,s.2.1),m.1)) ∧
    (¬ leftSupply supply s a o t →
      rank ((t.1,t.2.1),q.1) ≤ rank ((s.1,s.2.1),m.1)) := by
  rcases s with ⟨g,l₁,l₂⟩
  rcases t with ⟨g',t₁,t₂⟩
  cases hs : sched.move m.2.2 with
  | false =>
    cases o with
    | inr o => simp [publicProjectedController, hs, sharedComposeSource] at edge
    | inl o =>
      simp only [publicProjectedController, hs, Bool.false_eq_true, ↓reduceIte, sharedComposeSource] at edge
      obtain ⟨he,rfl⟩ := edge
      constructor
      · intro h
        simp only [publicProjectedController, hs, Bool.false_eq_true, ↓reduceIte, leftSupply] at h
        exact obl.own_supplied _ _ _ _ _ _ h₁ avoid he h
      · intro h
        simp only [publicProjectedController, hs, Bool.false_eq_true, ↓reduceIte, leftSupply] at h
        exact obl.own_unsupplied _ _ _ _ _ _ h₁ avoid he h
  | true =>
    cases o with
    | inl o => simp [publicProjectedController, hs, sharedComposeSource] at edge
    | inr o =>
      simp only [publicProjectedController, hs, ↓reduceIte, sharedComposeSource] at edge
      obtain ⟨he,rfl⟩ := edge
      have hg := (cert₂.step_closed _ _ _ _ _ _ h₂ he).2
      constructor
      · intro h
        simp [publicProjectedController, hs, leftSupply] at h
      · intro _
        exact obl.other _ _ _ _ h₁ avoid hg

theorem compositional_obligation_sound
    {src₁ : Source (G × S₁) A₁ O₁} {src₂ : Source (G × S₂) A₂ O₂}
    {ctl₁ : Moore A₁ O₁ M₁} {ctl₂ : Moore A₂ O₂ M₂}
    {c₁ c₂} {R₁ R₂ : G → G → Prop} {discharged supply rank}
    (cert₁ : LocalSafeCert src₁ ctl₁ c₁ R₁ R₂)
    (cert₂ : LocalSafeCert src₂ ctl₂ c₂ R₂ R₁)
    (obl : NonCircularLocalObligation src₁ ctl₁ c₁ R₂ discharged supply rank)
    (pub : O₁ ⊕ O₂ → P) (sched : Moore (Action Bool D) P Ms)
    (terminal : G × S₁ × S₂ → D → Prop)
    {k s m t q}
    (h₁ : c₁ ((s.1,s.2.1),m.1)) (h₂ : c₂ ((s.1,s.2.2),m.2.1))
    (bound : rank ((s.1,s.2.1),m.1) ≤ k) :
    ¬ SupplyPath (sharedComposeTermSource src₁ src₂ terminal)
      (publicProjectedTermController pub ctl₁ ctl₂ sched) (leftSupply supply)
      (fun s => ¬ discharged (s.1,s.2.1)) k s m t q := by
  intro path
  revert h₁ h₂ bound
  induction path with
  | here avoid =>
    intro h₁ h₂ bound
    exact Nat.not_lt_of_ge bound (obl.positive _ _ _ h₁ avoid)
  | supplied avoid hm edge supplied tail ih =>
    intro h₁ h₂ bound
    have heq := termSchedule_move pub ctl₁ ctl₂ sched _ _ hm
    rw [← heq] at edge supplied
    have preserve := compositional_cert_step cert₁ cert₂ pub (termSchedule sched) h₁ h₂ edge
    have drop := (compositional_rank_step cert₁ cert₂ obl pub (termSchedule sched) h₁ h₂ avoid edge).1 supplied
    exact ih preserve.1 preserve.2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le drop bound))
  | unsupplied avoid hm edge unsupplied tail ih =>
    intro h₁ h₂ bound
    have heq := termSchedule_move pub ctl₁ ctl₂ sched _ _ hm
    rw [← heq] at edge unsupplied
    have preserve := compositional_cert_step cert₁ cert₂ pub (termSchedule sched) h₁ h₂ edge
    have drop := (compositional_rank_step cert₁ cert₂ obl pub (termSchedule sched) h₁ h₂ avoid edge).2 unsupplied
    exact ih preserve.1 preserve.2 (Nat.le_trans drop bound)

namespace CompositionalExample
def left : Source (Bool × Unit) Unit Unit where
  step s _ _ t := t = (!s.1, ())
  permitted _ _ := True
def right : Source (Bool × Unit) Unit Unit where
  step _ _ _ t := t = (false, ())
  permitted _ _ := True
def leftEnum : Enumeration (Bool × Unit) Unit Unit where
  successors s _ := [((), (!s.1, ()))]
  permitted _ _ := true
def rightEnum : Enumeration (Bool × Unit) Unit Unit where
  successors _ _ := [((), (false, ()))]
  permitted _ _ := true
def controller : Moore Unit Unit Unit := ⟨fun _ => (), fun _ _ => ()⟩
def scheduler : Moore Bool Unit Bool := ⟨id, fun b _ => !b⟩
def joint := publicProjectedController (fun _ => ()) controller controller scheduler
def cert : List ((Bool × Unit) × Unit) := [((false,()),()), ((true,()),())]
def other (_ : Bool) : List Bool := [false, true]
theorem left_corresponds : Corresponds left leftEnum := by
  constructor
  · rintro ⟨g,⟨⟩⟩ ⟨⟩ ⟨⟩ ⟨g',⟨⟩⟩
    simp [left, leftEnum]
  · intro s a
    simp [left, leftEnum]
theorem right_corresponds : Corresponds right rightEnum := by
  constructor
  · rintro ⟨g,⟨⟩⟩ ⟨⟩ ⟨⟩ ⟨g',⟨⟩⟩
    simp [right, rightEnum]
  · intro s a
    simp [right, rightEnum]
theorem local_checks :
    certifyLocalSafe leftEnum controller cert other = true ∧
    certifyLocalSafe rightEnum controller cert other = true := by decide
theorem joint_check :
    check (sharedComposeEnum leftEnum rightEnum) joint
      2 (false,(),()) ((),(),false) = true := by decide
theorem both_peers_execute :
    Path (sharedComposeSource left right) joint 2 (false,(),()) ((),(),false)
      (false,(),()) ((),(),false) := by
  exact .next (t := (true,(),())) (o := .inl ()) ⟨rfl,rfl⟩
    (.next (t := (false,(),())) (o := .inr ()) ⟨rfl,rfl⟩ (.here 0 _ _))
end CompositionalExample

theorem compositional_agrees_with_joint :
    let e₁ := CompositionalExample.leftEnum
    let e₂ := CompositionalExample.rightEnum
    let ctl := CompositionalExample.controller
    let cert := CompositionalExample.cert
    let rely := CompositionalExample.other
    certifyLocalSafe e₁ ctl cert rely = true ∧
    certifyLocalSafe e₂ ctl cert rely = true ∧
    check (sharedComposeEnum e₁ e₂) CompositionalExample.joint
      2 (false,(),()) ((),(),false) = true :=
  ⟨CompositionalExample.local_checks.1, CompositionalExample.local_checks.2,
    CompositionalExample.joint_check⟩

namespace NonUnitCompositional

/-- Each peer completes its own work at its preferred gate value and hands
the gate to the other peer. `false` replies are environment deferrals. -/
def enumeration (preferred : Bool) : Enumeration (Bool × Bool) Unit Bool where
  successors s _ := (false,s) ::
    (if s.1 = preferred ∧ s.2 = false then [(true,(!preferred,true))] else [])
  permitted _ _ := true

def source (b : Bool) : Source (Bool × Bool) Unit Bool where
  step s a o t := (o,t) ∈ (enumeration b).successors s a
  permitted _ _ := True

theorem corresponds (b : Bool) : Corresponds (source b) (enumeration b) :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩

def ctl : Moore Unit Bool Unit := ⟨fun _ => (), fun _ _ => ()⟩
def schedule : Moore Bool Unit Bool := ⟨id, fun b _ => !b⟩
def termSchedule : Moore (Action Bool Unit) Unit Bool := ⟨Action.cont, schedule.update⟩
def cert : List ((Bool × Bool) × Unit) :=
  [((false,false),()), ((false,true),()), ((true,false),()), ((true,true),())]
def rely (_ : Bool) : List Bool := [false,true]
def dischargedB (s : Bool × Bool) := s.2
def supplyB (_ : Bool × Bool) (_ : Unit) (o : Bool) (_ : Bool × Bool) := o
def rank (p : (Bool × Bool) × Unit) := if p.1.2 then 0 else 1

theorem local_checks :
    cert.length = 4 ∧
    certifyLocalSafe (enumeration false) ctl cert rely = true ∧
    certifyLocalSafe (enumeration true) ctl cert rely = true ∧
    certifyLocalObligation (enumeration false) ctl cert rely dischargedB supplyB rank = true := by
  decide

private theorem cover (g g' : Bool) (_ : True) : g' ∈ rely g := by cases g <;> cases g' <;> decide

theorem safeCert (b : Bool) : LocalSafeCert (source b) ctl (· ∈ cert) (fun _ _ => True) (fun _ _ => True) :=
  certifyLocalSafe_sound (corresponds b)
    (by cases b; exact local_checks.2.1; exact local_checks.2.2.1) cover (fun _ _ _ _ _ _ _ _ => trivial)

theorem joint_safe (n : Nat) :
    Safe (sharedComposeSource (source false) (source true))
      (publicProjectedController (fun _ => ()) ctl ctl schedule) n (false,false,false) ((),(),false) :=
  compositional_safety_sound (safeCert false) (safeCert true) _ schedule (by decide) (by decide) n

theorem left_obligation {t q} :
    ¬ SupplyPath (sharedComposeTermSource (source false) (source true) (fun _ _ : _ => False))
      (publicProjectedTermController (fun _ => ()) ctl ctl termSchedule)
      (leftSupply (fun _ _ o _ => o = true)) (fun s => s.2.1 ≠ true)
      1 (false,false,false) ((),(),false) t q :=
  compositional_obligation_sound (safeCert false) (safeCert true)
    (certifyLocalObligation_sound (corresponds false) local_checks.2.2.2 cover (fun _ => Iff.rfl)
      (fun _ _ _ _ => Iff.rfl)) _ termSchedule _ (by decide) (by decide) (by decide)

theorem both_complete :
    Path (sharedComposeSource (source false) (source true))
      (publicProjectedController (fun _ => ()) ctl ctl schedule) 2
      (false,false,false) ((),(),false) (false,true,true) ((),(),false) :=
  .next (t := (true,true,false)) (o := .inl true) ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩
    (.next (t := (false,true,true)) (o := .inr true) ⟨List.Mem.tail _ List.mem_cons_self,rfl⟩ (.here 0 _ _))

end NonUnitCompositional

namespace Starvation
/-- Each left edge completes another request; right service is independent. -/
def left : Source (Unit × Nat) Unit Unit where
  step s _ _ t := t = ((),s.2+1)
  permitted _ _ := True
def right : Source (Unit × Bool) Unit Unit where
  step _ _ _ t := t = ((),true)
  permitted _ _ := True
def ctl : Moore (Action (Unit ⊕ Unit) Unit) (Unit ⊕ Unit) Unit where
  move _ := .cont (.inl ())
  update _ _ := ()
def completed : Unit × Nat × Bool → Unit ⊕ Unit → Unit ⊕ Unit → Unit × Nat × Bool → Prop
  | _, .inl _, .inl _, _ => True
  | _, _, _, _ => False
def rightCompleted : Unit × Nat × Bool → Unit ⊕ Unit → Unit ⊕ Unit → Unit × Nat × Bool → Prop
  | _, .inr _, .inr _, _ => True
  | _, _, _, _ => False

def globalCompleted (s : Unit × Nat × Bool) (a o : Unit ⊕ Unit) (t : Unit × Nat × Bool) : Prop :=
  completed s a o t ∨ rightCompleted s a o t

/-- A counted completion is never a completion of the right request. -/
theorem completion_disjoint (s a o t) :
    completed s a o t → ¬ rightCompleted s a o t := by
  cases a <;> cases o <;> simp [completed, rightCompleted]
theorem paths {supply} (includeLeft : ∀ s a o t, completed s a o t → supply s a o t)
    (k n : Nat) :
    SupplyPath (sharedComposeTermSource left right (fun _ _ => True)) ctl supply
      (fun s => s.2.2 = false) k ((),n,false) () ((),n+k,false) () := by
  induction k generalizing n with
  | zero => exact .here rfl
  | succ k ih =>
    have h := ih (n+1)
    have eq : n + 1 + k = n + (k+1) := by simp only [Nat.add_assoc, Nat.add_comm 1 k]
    rw [eq] at h
    exact .supplied (t := ((),n+1,false)) (o := .inl ()) rfl rfl ⟨rfl,rfl⟩
      (includeLeft _ _ _ _ trivial) h
end Starvation

/-- Arbitrarily many real left completions leave the right request pending,
although a right completion edge is available at every cut. -/
theorem global_supply_starves_peer2 (k : Nat) :
    SupplyPath (sharedComposeTermSource Starvation.left Starvation.right (fun _ _ => True))
      Starvation.ctl Starvation.globalCompleted (fun s => s.2.2 = false)
      k ((),0,false) () ((),k,false) () ∧
    SupplyPath (sharedComposeTermSource Starvation.left Starvation.right (fun _ _ => True))
      Starvation.ctl Starvation.completed (fun s => s.2.2 = false)
      k ((),0,false) () ((),k,false) () ∧
    ∀ n, (sharedComposeSource Starvation.left Starvation.right).step
      ((),n,false) (.inr ()) (.inr ()) ((),n,true) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.zero_add] using Starvation.paths (supply := Starvation.globalCompleted)
      (fun _ _ _ _ h => Or.inl h) k 0
  · simpa only [Nat.zero_add] using Starvation.paths (fun _ _ _ _ h => h) k 0
  · intro n
    exact ⟨rfl,rfl⟩

end SourceOracle
