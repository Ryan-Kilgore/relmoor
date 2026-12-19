import Terminal

namespace SourceOracle
open Core3 (Moore)

/-- A crash is an explicit command and observation. It resets only volatile
state; the controller still receives the observation and updates normally. -/
def crashSource (src : Source (Dur × Vol) A O) (v₀ : Vol) :
    Source (Dur × Vol) (Option A) (Option O) where
  step s a o t := match a, o with
    | some a, some o => src.step s a o t
    | none, none => t = (s.1, v₀)
    | _, _ => False
  permitted s a := match a with
    | some a => src.permitted s a
    | none => True

/-- Normal rows are mapped exactly; the crash row contains one reset edge. -/
def crashEnum (e : Enumeration (Dur × Vol) A O) (v₀ : Vol) :
    Enumeration (Dur × Vol) (Option A) (Option O) where
  successors s a := match a with
    | some a => (e.successors s a).map (fun (o,t) => (some o,t))
    | none => [(none, (s.1, v₀))]
  permitted s a := match a with
    | some a => e.permitted s a
    | none => true

def crashTermSource (src : TermSource (Dur × Vol) A O D) (v₀ : Vol) :
    TermSource (Dur × Vol) (Option A) (Option O) D where
  toSource := crashSource src.toSource v₀
  terminal := src.terminal

def crashTermEnum (e : TermEnum (Dur × Vol) A O D) (v₀ : Vol) :
    TermEnum (Dur × Vol) (Option A) (Option O) D where
  toEnumeration := crashEnum e.toEnumeration v₀
  terminal := e.terminal

theorem crash_corresponds {src : Source (Dur × Vol) A O}
    {e : Enumeration (Dur × Vol) A O} (rows : Corresponds src e) (v₀ : Vol) :
    Corresponds (crashSource src v₀) (crashEnum e v₀) := by
  constructor
  · intro s a o t
    cases a with
    | none =>
      cases o <;> simp only [crashEnum, crashSource, List.mem_singleton, Prod.mk.injEq,
        Option.some_ne_none, false_and, true_and]
    | some a =>
      cases o with
      | none =>
        simp only [crashEnum, crashSource, List.mem_map, Prod.mk.injEq,
          Option.some_ne_none, false_and, and_false, exists_false]
      | some o =>
        simp only [crashEnum, crashSource, List.mem_map]
        constructor
        · rintro ⟨⟨o', u⟩, mem, eq⟩
          have ho : o' = o := Option.some.inj (congrArg Prod.fst eq)
          have hu : u = t := congrArg Prod.snd eq
          subst o'
          subst u
          exact (rows.1 s a o t).mp mem
        · intro edge
          exact ⟨(o,t), (rows.1 s a o t).mpr edge, rfl⟩
  · intro s a
    cases a with
    | none => simp only [crashEnum, crashSource]
    | some a => exact rows.2 s a

theorem crash_termCorresponds {src : TermSource (Dur × Vol) A O D}
    {e : TermEnum (Dur × Vol) A O D} (rows : TermCorresponds src e) (v₀ : Vol) :
    TermCorresponds (crashTermSource src v₀) (crashTermEnum e v₀) :=
  ⟨crash_corresponds rows.1 v₀, rows.2⟩

theorem crash_ready_some (src : Source (Dur × Vol) A O) (v₀ : Vol)
    (s : Dur × Vol) (a : A) :
    Ready (crashSource src v₀) s (some a) ↔ Ready src s a := by
  constructor
  · rintro ⟨hp, o, t, edge⟩
    cases o with
    | none => cases edge
    | some o => exact ⟨hp, o, t, edge⟩
  · rintro ⟨hp, o, t, edge⟩
    exact ⟨hp, some o, t, edge⟩

theorem crash_ready_none (src : Source (Dur × Vol) A O) (v₀ : Vol)
    (s : Dur × Vol) : Ready (crashSource src v₀) s none :=
  ⟨True.intro, none, (s.1, v₀), rfl⟩

/-- Preservation concerns every normal edge, regardless of permission. -/
theorem crash_durable_invariant_step {src : Source (Dur × Vol) A O}
    {I : Dur → Prop} (v₀ : Vol)
    (preserves : ∀ s a o t, src.step s a o t → I s.1 → I t.1)
    {s a o t} (edge : (crashSource src v₀).step s a o t) (init : I s.1) : I t.1 := by
  cases a with
  | none =>
    cases o with
    | none =>
      change t = (s.1, v₀) at edge
      cases edge
      exact init
    | some o => cases edge
  | some a =>
    cases o with
    | none => cases edge
    | some o => exact preserves s a o t edge init

theorem crash_durable_invariant_path {src : Source (Dur × Vol) A O}
    {I : Dur → Prop} {ctl : Moore (Option A) (Option O) M} (v₀ : Vol)
    (preserves : ∀ s a o t, src.step s a o t → I s.1 → I t.1)
    {n s m t q} (path : Path (crashSource src v₀) ctl n s m t q)
    (init : I s.1) : I t.1 := by
  induction path with
  | here => exact init
  | next edge rest ih => exact ih (crash_durable_invariant_step v₀ preserves edge init)

theorem crash_durable_invariant_terminalPath {src : TermSource (Dur × Vol) A O D}
    {I : Dur → Prop} {ctl : Moore (Action (Option A) D) (Option O) M} (v₀ : Vol)
    (preserves : ∀ s a o t, src.step s a o t → I s.1 → I t.1)
    {n s m t q} (path : TerminalPath (crashTermSource src v₀) ctl n s m t q)
    (init : I s.1) : I t.1 := by
  induction path with
  | here => exact init
  | next move edge rest ih => exact ih (crash_durable_invariant_step v₀ preserves edge init)

/-- For each command the environment may take a normal edge or reset only
the volatile state. Permission remains the original command permission. -/
def envCrashSource (src : Source (Dur × Vol) A O) (v₀ : Vol) :
    Source (Dur × Vol) A (Option O) where
  step s a o t := match o with
    | some o => src.step s a o t
    | none => t = (s.1, v₀)
  permitted := src.permitted

def envCrashEnum (e : Enumeration (Dur × Vol) A O) (v₀ : Vol) :
    Enumeration (Dur × Vol) A (Option O) where
  successors s a := (none, (s.1, v₀)) :: (e.successors s a).map (fun (o,t) => (some o,t))
  permitted := e.permitted

def envCrashTermSource (src : TermSource (Dur × Vol) A O D) (v₀ : Vol) :
    TermSource (Dur × Vol) A (Option O) D where
  toSource := envCrashSource src.toSource v₀
  terminal := src.terminal

def envCrashTermEnum (e : TermEnum (Dur × Vol) A O D) (v₀ : Vol) :
    TermEnum (Dur × Vol) A (Option O) D where
  toEnumeration := envCrashEnum e.toEnumeration v₀
  terminal := e.terminal

theorem envCrash_corresponds {src : Source (Dur × Vol) A O}
    {e : Enumeration (Dur × Vol) A O} (rows : Corresponds src e) (v₀ : Vol) :
    Corresponds (envCrashSource src v₀) (envCrashEnum e v₀) := by
  refine ⟨?_, rows.2⟩
  intro s a o t
  cases o with
  | none =>
    simp only [envCrashEnum, envCrashSource, List.mem_cons, List.mem_map, Prod.mk.injEq,
      Option.some_ne_none, false_and, and_false, exists_false, or_false, true_and]
  | some o =>
    simp only [envCrashEnum, envCrashSource, List.mem_cons, Prod.mk.injEq, Option.some_ne_none,
      false_and, false_or, List.mem_map]
    constructor
    · rintro ⟨⟨o', u⟩, mem, eq⟩
      have ho : o' = o := Option.some.inj eq.1
      have hu : u = t := eq.2
      subst o'
      subst u
      exact (rows.1 s a o t).mp mem
    · intro edge
      exact ⟨(o,t), (rows.1 s a o t).mpr edge, rfl, rfl⟩

theorem envCrash_termCorresponds {src : TermSource (Dur × Vol) A O D}
    {e : TermEnum (Dur × Vol) A O D} (rows : TermCorresponds src e) (v₀ : Vol) :
    TermCorresponds (envCrashTermSource src v₀) (envCrashTermEnum e v₀) :=
  ⟨envCrash_corresponds rows.1 v₀, rows.2⟩

theorem envCrash_durable_invariant_step {src : Source (Dur × Vol) A O}
    {I : Dur → Prop} (v₀ : Vol)
    (preserves : ∀ s a o t, src.step s a o t → I s.1 → I t.1)
    {s a o t} (edge : (envCrashSource src v₀).step s a o t) (init : I s.1) : I t.1 := by
  cases o with
  | none =>
    change t = (s.1, v₀) at edge
    cases edge
    exact init
  | some o => exact preserves s a o t edge init

theorem envCrash_durable_invariant_path {src : Source (Dur × Vol) A O}
    {I : Dur → Prop} {ctl : Moore A (Option O) M} (v₀ : Vol)
    (preserves : ∀ s a o t, src.step s a o t → I s.1 → I t.1)
    {n s m t q} (path : Path (envCrashSource src v₀) ctl n s m t q)
    (init : I s.1) : I t.1 := by
  induction path with
  | here => exact init
  | next edge rest ih => exact ih (envCrash_durable_invariant_step v₀ preserves edge init)

theorem envCrash_durable_invariant_terminalPath {src : TermSource (Dur × Vol) A O D}
    {I : Dur → Prop} {ctl : Moore (Action A D) (Option O) M} (v₀ : Vol)
    (preserves : ∀ s a o t, src.step s a o t → I s.1 → I t.1)
    {n s m t q} (path : TerminalPath (envCrashTermSource src v₀) ctl n s m t q)
    (init : I s.1) : I t.1 := by
  induction path with
  | here => exact init
  | next move edge rest ih => exact ih (envCrash_durable_invariant_step v₀ preserves edge init)

private def durableRead (n : Nat) : Source (Fin n × Bool) Unit (Fin n) where
  step s _ o t := o = s.1 ∧ t = s
  permitted _ _ := True

/-- Every durable value can be an initial value. All paths preserve it;
every crash wipes the volatile bit, and the next normal read distinguishes
any two different values without changing the single policy mode. -/
theorem durable_states_vs_single_mode (n : Nat) :
    ∃ ctl : Moore Unit (Option (Fin n)) Unit,
      let src := envCrashSource (durableRead n) false
      (∀ k d v t, Path src ctl k (d,v) () t () → t.1 = d) ∧
      (∀ d v t, src.step (d,v) (ctl.move ()) none t ↔ t = (d,false)) ∧
      (∀ d, src.step (d,false) (ctl.move ()) (some d) (d,false)) ∧
      (∀ d₁ d₂, d₁ ≠ d₂ → ∀ t, ¬ src.step (d₂,false) (ctl.move ()) (some d₁) t) := by
  refine ⟨⟨fun _ => (), fun _ _ => ()⟩, ?_, fun _ _ _ => Iff.rfl, fun _ => ⟨rfl,rfl⟩,
    fun _ _ ne _ edge => ne edge.1⟩
  intro k d v t path
  exact envCrash_durable_invariant_path (src := durableRead n) (I := fun x => x = d) false
    (fun _ _ _ _ edge inv => (congrArg Prod.fst edge.2).trans inv) path rfl

namespace CrashExample

def source : Source (Unit × Bool) Unit Unit where
  step s _ _ t := t = s
  permitted _ _ := True

def V_inv (s : Unit × Bool) : Prop := s.2 = true

end CrashExample

/-- Normal transitions preserve this volatile invariant and include a real edge,
while the explicit crash from the same state destroys the invariant. -/
theorem volatile_invariant_lost_on_crash :
    (∀ s a o t, CrashExample.source.step s a o t →
      CrashExample.V_inv s → CrashExample.V_inv t) ∧
    CrashExample.source.step ((), true) () () ((), true) ∧
    CrashExample.V_inv ((), true) ∧
    (crashSource CrashExample.source false).step ((), true) none none ((), false) ∧
    ¬ CrashExample.V_inv ((), false) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro s a o t edge inv
    change t = s at edge
    cases edge
    exact inv
  · intro h
    cases h

end SourceOracle
