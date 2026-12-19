import SharedCompose
import CrashBoundary

namespace SourceOracle
open Core3 (Moore)

private def projectedUpdate (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (tick : Ms → P → Ms) (m : M₁ × M₂ × Ms) :
    O₁ ⊕ O₂ → M₁ × M₂ × Ms
  | .inl x => (ctl₁.update m.1 x, m.2.1, tick m.2.2 (pub (.inl x)))
  | .inr x => (m.1, ctl₂.update m.2.1 x, tick m.2.2 (pub (.inr x)))

/-- Each observation reaches only the addressed peer and its public projection
reaches the scheduler. Even `pub := id` grants no direct access to the plant
or either peer's local memory. -/
def publicProjectedController (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂) (sched : Moore Bool P Ms) :
    Moore (A₁ ⊕ A₂) (O₁ ⊕ O₂) (M₁ × M₂ × Ms) where
  move m := if sched.move m.2.2 then .inr (ctl₂.move m.2.1) else .inl (ctl₁.move m.1)
  update := projectedUpdate pub ctl₁ ctl₂ sched.update

/-- Only the scheduler decides whether and what to report; stopping takes no edge. -/
def publicProjectedTermController (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) P Ms) :
    Moore (Action (A₁ ⊕ A₂) D) (O₁ ⊕ O₂) (M₁ × M₂ × Ms) where
  move m := match sched.move m.2.2 with
    | .stop d => .stop d
    | .cont false => .cont (.inl (ctl₁.move m.1))
    | .cont true => .cont (.inr (ctl₂.move m.2.1))
  update := projectedUpdate pub ctl₁ ctl₂ sched.update

/-- The scheduler sees one indistinguishable tick per observation. -/
def projectedController (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore Bool Unit Ms) : Moore (A₁ ⊕ A₂) (O₁ ⊕ O₂) (M₁ × M₂ × Ms) where
  move m := if sched.move m.2.2 then .inr (ctl₂.move m.2.1) else .inl (ctl₁.move m.1)
  update := projectedUpdate (fun _ => ()) ctl₁ ctl₂ sched.update

def projectedTermController (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) Unit Ms) :
    Moore (Action (A₁ ⊕ A₂) D) (O₁ ⊕ O₂) (M₁ × M₂ × Ms) where
  move m := match sched.move m.2.2 with
    | .stop d => .stop d
    | .cont false => .cont (.inl (ctl₁.move m.1))
    | .cont true => .cont (.inr (ctl₂.move m.2.1))
  update := projectedUpdate (fun _ => ()) ctl₁ ctl₂ sched.update

theorem publicProjected_blind_eq (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore Bool Unit Ms) (term : Moore (Action Bool D) Unit Ms) :
    publicProjectedController (fun _ => ()) ctl₁ ctl₂ sched = projectedController ctl₁ ctl₂ sched ∧
    publicProjectedTermController (fun _ => ()) ctl₁ ctl₂ term = projectedTermController ctl₁ ctl₂ term :=
  ⟨rfl, rfl⟩

theorem public_update_isolates (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore Bool P Ms) (term : Moore (Action Bool D) P Ms) (m : M₁ × M₂ × Ms) :
    (∀ x, ((publicProjectedController pub ctl₁ ctl₂ sched).update m (.inl x)).2.1 = m.2.1 ∧
          ((publicProjectedTermController pub ctl₁ ctl₂ term).update m (.inl x)).2.1 = m.2.1) ∧
    (∀ y, ((publicProjectedController pub ctl₁ ctl₂ sched).update m (.inr y)).1 = m.1 ∧
          ((publicProjectedTermController pub ctl₁ ctl₂ term).update m (.inr y)).1 = m.1) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

private theorem projected_run (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂) (sched : Moore B P Ms)
    (move : M₁ × M₂ × Ms → C) (m : M₁ × M₂ × Ms) (xs : List (O₁ ⊕ O₂)) :
    ((Moore.mk move (projectedUpdate pub ctl₁ ctl₂ sched.update)).run m xs).2.2 =
      sched.run m.2.2 (xs.map pub) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => cases x <;> exact ih _

theorem publicProjected_full_reply (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore Bool (O₁ ⊕ O₂) Ms) (term : Moore (Action Bool D) (O₁ ⊕ O₂) Ms)
    (m : M₁ × M₂ × Ms) (xs : List (O₁ ⊕ O₂)) :
    ((publicProjectedController id ctl₁ ctl₂ sched).run m xs).2.2 = sched.run m.2.2 xs ∧
    ((publicProjectedTermController id ctl₁ ctl₂ term).run m xs).2.2 = term.run m.2.2 xs := by
  have h := projected_run id ctl₁ ctl₂ sched (publicProjectedController id ctl₁ ctl₂ sched).move m xs
  have ht := projected_run id ctl₁ ctl₂ term (publicProjectedTermController id ctl₁ ctl₂ term).move m xs
  rw [List.map_id] at h ht
  exact ⟨h, ht⟩

theorem public_scheduler_projection (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂) (sched : Moore Bool P Ms)
    (m : M₁ × M₂ × Ms) (xs ys : List (O₁ ⊕ O₂)) (same : xs.map pub = ys.map pub) :
    let c := publicProjectedController pub ctl₁ ctl₂ sched
    (c.run m xs).2.2 = (c.run m ys).2.2 ∧
      sched.move (c.run m xs).2.2 = sched.move (c.run m ys).2.2 := by
  let c := publicProjectedController pub ctl₁ ctl₂ sched
  have h : (c.run m xs).2.2 = (c.run m ys).2.2 :=
    (projected_run pub ctl₁ ctl₂ sched c.move m xs).trans
      ((congrArg (sched.run m.2.2) same).trans (projected_run pub ctl₁ ctl₂ sched c.move m ys).symm)
  exact ⟨h, congrArg sched.move h⟩

theorem public_term_scheduler_run (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂) (sched : Moore (Action Bool D) P Ms)
    (m : M₁ × M₂ × Ms) (xs : List (O₁ ⊕ O₂)) :
    ((publicProjectedTermController pub ctl₁ ctl₂ sched).run m xs).2.2 =
      sched.run m.2.2 (xs.map pub) :=
  projected_run pub ctl₁ ctl₂ sched (publicProjectedTermController pub ctl₁ ctl₂ sched).move m xs

private theorem public_stop_iff (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) P Ms) (m : M₁ × M₂ × Ms) (d : D) :
    (publicProjectedTermController pub ctl₁ ctl₂ sched).move m = .stop d ↔
      sched.move m.2.2 = .stop d := by
  cases h : sched.move m.2.2 with
  | stop d' => simp [publicProjectedTermController, h]
  | cont b => cases b <;> simp [publicProjectedTermController, h]

/-- Equality of public streams already implies equal length; the explicit
length hypothesis records the common decision index. -/
theorem public_stop_requires_separation (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂) (sched : Moore (Action Bool D) P Ms)
    (m : M₁ × M₂ × Ms) (xs ys : List (O₁ ⊕ O₂)) (_sameIndex : xs.length = ys.length)
    (same : xs.map pub = ys.map pub) (d : D) :
    let c := publicProjectedTermController pub ctl₁ ctl₂ sched
    c.move (c.run m xs) = .stop d → c.move (c.run m ys) = .stop d := by
  intro c h
  have hs := (public_stop_iff pub ctl₁ ctl₂ sched (c.run m xs) d).mp h
  rw [public_term_scheduler_run pub ctl₁ ctl₂ sched m xs, same,
    ← public_term_scheduler_run pub ctl₁ ctl₂ sched m ys] at hs
  exact (public_stop_iff pub ctl₁ ctl₂ sched (c.run m ys) d).mpr hs

theorem public_stop_not_terminalSafe (pub : O₁ ⊕ O₂ → P)
    (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂) (sched : Moore (Action Bool D) P Ms)
    {src : TermSource S (A₁ ⊕ A₂) (O₁ ⊕ O₂) D}
    {m : M₁ × M₂ × Ms} {s t d} {xs ys : List (O₁ ⊕ O₂)}
    (sameIndex : xs.length = ys.length) (same : xs.map pub = ys.map pub) :
    let c := publicProjectedTermController pub ctl₁ ctl₂ sched
    TerminalPath src c ys.length s m t (c.run m ys) →
      ¬ src.terminal t d → c.move (c.run m xs) = .stop d → ¬ TerminalSafe src c ys.length s m := by
  intro c path untrue stop safe
  have forced := public_stop_requires_separation pub ctl₁ ctl₂ sched m xs ys sameIndex same d stop
  have truth := safe _ _ path
  rw [forced] at truth
  exact untrue truth

theorem public_blind_allCrash_stop (ctl₁ : Moore A₁ (Option O₁) M₁)
    (ctl₂ : Moore A₂ O₂ M₂) (sched : Moore (Action Bool D) Unit Ms)
    (m : M₁ × M₂ × Ms) (xs : List (Option O₁ ⊕ O₂)) (d : D) :
    let c := projectedTermController ctl₁ ctl₂ sched
    c.move (c.run m xs) = .stop d →
      c.move (c.run m (List.replicate xs.length (.inl none))) = .stop d :=
  public_stop_requires_separation (fun _ => ()) ctl₁ ctl₂ sched m xs _
    List.length_replicate.symm (by rw [List.map_const', List.map_replicate]) d

/-- On the environment-crash source, a blind scheduler that continues
at every earlier tick admits a crash at each of them, with no durable change. -/
theorem projected_allCrash_path {src : TermSource (Dur × Vol) (A₁ ⊕ A₂) (O₁ ⊕ O₂) D}
    (reset : Vol) (ctl₁ : Moore A₁ (Option O₁) M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) Unit Ms) (k : Nat) (s : Dur × Vol) (m : M₁ × M₂ × Ms)
    (continues : ∀ i < k, ∃ b, sched.move (sched.run m.2.2 (List.replicate i ())) = .cont b) :
    let c := projectedTermController ctl₁ ctl₂ sched
    let lifted := c.map id (fun _ o => match o with
      | none => .inl none
      | some (.inl o) => .inl (some o)
      | some (.inr o) => .inr o)
    ∃ t, t.1 = s.1 ∧
      TerminalPath (envCrashTermSource src reset) lifted k s m t
        (c.run m (List.replicate k (.inl none))) := by
  dsimp only
  induction k generalizing s m with
  | zero => exact ⟨s, rfl, .here 0 s m⟩
  | succ k ih =>
    obtain ⟨b, hm⟩ := continues 0 (Nat.zero_lt_succ _)
    change sched.move m.2.2 = .cont b at hm
    obtain ⟨t, dur, path⟩ := ih (s.1, reset) (ctl₁.update m.1 none, m.2.1, sched.update m.2.2 ())
      (fun i hi => by simpa only [List.replicate_succ, Moore.run] using continues (i+1) (Nat.succ_lt_succ hi))
    refine ⟨t, dur, ?_⟩
    rw [List.replicate_succ]
    cases b with
    | false =>
      exact .next (a := .inl (ctl₁.move m.1)) (o := none)
        (by simp [projectedTermController, hm]) rfl path
    | true =>
      exact .next (a := .inr (ctl₂.move m.2.1)) (o := none)
        (by simp [projectedTermController, hm]) rfl path

theorem projected_stop_on_allCrash_path {src : TermSource (Dur × Vol) (A₁ ⊕ A₂) (O₁ ⊕ O₂) D}
    (reset : Vol) (ctl₁ : Moore A₁ (Option O₁) M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) Unit Ms) (s : Dur × Vol) (m : M₁ × M₂ × Ms)
    (xs : List (Option O₁ ⊕ O₂)) (d : D)
    (continues : ∀ i < xs.length, ∃ b, sched.move (sched.run m.2.2 (List.replicate i ())) = .cont b) :
    let c := projectedTermController ctl₁ ctl₂ sched
    let lifted := c.map id (fun _ o => match o with
      | none => .inl none
      | some (.inl o) => .inl (some o)
      | some (.inr o) => .inr o)
    c.move (c.run m xs) = .stop d →
      ∃ t q, t.1 = s.1 ∧ TerminalPath (envCrashTermSource src reset) lifted xs.length s m t q ∧
        lifted.move q = .stop d := by
  intro c lifted stop
  obtain ⟨t, dur, path⟩ := projected_allCrash_path (src := src) reset ctl₁ ctl₂ sched xs.length s m continues
  exact ⟨t, c.run m (List.replicate xs.length (.inl none)), dur, path,
    public_blind_allCrash_stop ctl₁ ctl₂ sched m xs d stop⟩

theorem projected_update_isolates (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore Bool Unit Ms) (m : M₁ × M₂ × Ms) :
    (∀ x, ((projectedController ctl₁ ctl₂ sched).update m (.inl x)).2.1 = m.2.1) ∧
    (∀ y, ((projectedController ctl₁ ctl₂ sched).update m (.inr y)).1 = m.1) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem projected_term_update (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore (Action Bool D) Unit Ms) (m : M₁ × M₂ × Ms) (o : O₁ ⊕ O₂) :
    (projectedTermController ctl₁ ctl₂ sched).update m o =
      (projectedController ctl₁ ctl₂ ⟨fun _ => false, sched.update⟩).update m o := rfl

/-- The scheduler's final memory depends only on the number of observations. -/
theorem projected_scheduler_blind (ctl₁ : Moore A₁ O₁ M₁) (ctl₂ : Moore A₂ O₂ M₂)
    (sched : Moore Bool Unit Ms) (m : M₁ × M₂ × Ms) (xs : List (O₁ ⊕ O₂)) :
    ((projectedController ctl₁ ctl₂ sched).run m xs).2.2 =
      sched.run m.2.2 (List.replicate xs.length ()) := by
  exact (projected_run (fun _ => ()) ctl₁ ctl₂ sched (projectedController ctl₁ ctl₂ sched).move m xs).trans
    (congrArg (sched.run m.2.2) List.map_const')

namespace ObserverSep

/-- The first peer privately observes the secret while publicly revealing that
it has done so. It is enabled only before that reveal. -/
def left : Source ((Bool × Bool) × Unit) Unit Bool where
  step s _ o t := o = s.1.1 ∧ t = ((s.1.1, true), ())
  permitted s _ := s.1.2 = false

def right : Source ((Bool × Bool) × Unit) Bool Unit where
  step s _ _ t := t = s
  permitted s a := s.1.2 = true ∧ a = s.1.1

def source := sharedComposeSource left right

def leftEnum : Enumeration ((Bool × Bool) × Unit) Unit Bool where
  successors s _ := [(s.1.1, ((s.1.1, true), ()))]
  permitted s _ := !s.1.2

def rightEnum : Enumeration ((Bool × Bool) × Unit) Bool Unit where
  successors s _ := [((), s)]
  permitted s a := s.1.2 && (a == s.1.1)

def enumeration := sharedComposeEnum leftEnum rightEnum

theorem left_corresponds : Corresponds left leftEnum := by
  constructor
  · rintro ⟨⟨secret, revealed⟩, ⟨⟩⟩ ⟨⟩ o ⟨⟨secret', revealed'⟩, ⟨⟩⟩
    simp [left, leftEnum, and_comm]
  · rintro ⟨⟨secret, revealed⟩, ⟨⟩⟩ ⟨⟩
    cases revealed <;> simp [left, leftEnum]

theorem right_corresponds : Corresponds right rightEnum := by
  constructor
  · rintro ⟨⟨secret, revealed⟩, ⟨⟩⟩ a ⟨⟩ ⟨⟨secret', revealed'⟩, ⟨⟩⟩
    simp only [right, rightEnum, List.mem_singleton, Prod.mk.injEq, true_and]
  · rintro ⟨⟨secret, revealed⟩, ⟨⟩⟩ a
    change (revealed && (a == secret)) = true ↔ (revealed = true ∧ a = secret)
    cases secret <;> cases revealed <;> cases a <;> decide

theorem corresponds : Corresponds source enumeration :=
  sharedCompose_corresponds left_corresponds right_corresponds

/-- The global controller remembers the observation and can issue its value. -/
def global : Moore (Unit ⊕ Bool) (Bool ⊕ Unit) (Option Bool) where
  move m := match m with
    | none => .inl ()
    | some b => .inr b
  update m o := match o with
    | .inl b => some b
    | .inr _ => m

def initial : List ((Bool × Bool) × Unit × Unit) :=
  [((false, false), (), ()), ((true, false), (), ())]

theorem global_pass : checkInitial enumeration global 1 initial none = true := by decide

theorem global_wins : ∀ b, Safe source global 1 ((b, false), (), ()) none := by
  intro b
  apply (checkInitial_iff corresponds global 1 initial none).1 global_pass
  cases b with
  | false => exact List.Mem.head _
  | true => exact List.Mem.tail _ (List.Mem.head _)

/-- Neither the blind scheduler nor peer two can distinguish the private
revelations, even for arbitrary memory types and common initial memories. -/
theorem projected_cannot_win (ctl₁ : Moore Unit Bool M₁) (ctl₂ : Moore Bool Unit M₂)
    (sched : Moore Bool Unit Ms) (m : M₁ × M₂ × Ms) :
    ¬ (Safe source (projectedController ctl₁ ctl₂ sched) 1 ((false, false), (), ()) m ∧
       Safe source (projectedController ctl₁ ctl₂ sched) 1 ((true, false), (), ()) m) := by
  intro ⟨hfalse, htrue⟩
  have start := hfalse _ _ (Path.here 1 _ _)
  cases hs : sched.move m.2.2 with
  | true =>
    simp [Ready, source, sharedComposeSource, projectedController, hs, right] at start
  | false =>
    have edgeF : source.step ((false, false), (), ())
        ((projectedController ctl₁ ctl₂ sched).move m) (.inl false)
        ((false, true), (), ()) := by
      simp [source, sharedComposeSource, projectedController, hs, left]
    have edgeT : source.step ((true, false), (), ())
        ((projectedController ctl₁ ctl₂ sched).move m) (.inl true)
        ((true, true), (), ()) := by
      simp [source, sharedComposeSource, projectedController, hs, left]
    have hf := hfalse _ _ (Path.next edgeF (Path.here 0 _ _))
    have ht := htrue _ _ (Path.next edgeT (Path.here 0 _ _))
    cases hn : sched.move (sched.update m.2.2 ()) <;>
      cases hb : ctl₂.move m.2.1 <;>
      simp [Ready, source, sharedComposeSource, projectedController, projectedUpdate,
        left, right, hn, hb] at hf ht

end ObserverSep
end SourceOracle
