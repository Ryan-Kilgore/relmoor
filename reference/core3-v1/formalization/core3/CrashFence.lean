import BoundedTags
import CrashComplete

namespace SourceOracle.Contracts.CrashFence
open Core3 (Moore)
open Synthesis Synthesis.Terminal
open CrashComplete (Command)

/-- A logical clock retains the displacement since issue; the modular clock
retains the current tag and uses a fixed, saved request tag. -/
structure Clock (T : Type) where
  decode : T → Nat
  encode : Nat → T

def logical : Clock Nat := ⟨id,id⟩

def modular (req : Fin M) : Clock (Fin M) where
  decode cur := BoundedTags.decodedAge M cur.val req.val
  encode age := ⟨(req.val+age)%M, Nat.mod_lt _ (Nat.zero_lt_of_lt req.isLt)⟩

theorem modular_exact (req : Fin M) (h : age < M) :
    (modular req).decode ((modular req).encode age) = age :=
  BoundedTags.decodedAge_sum req.isLt h

inductive State (T : Type) where
  | active (epoch : Option T) (work : CrashComplete.State)
  | rejected (work : CrashComplete.State)
  deriving DecidableEq, Repr

inductive Obs where
  | crash (o : CrashComplete.Obs) | stale
  deriving DecidableEq, Repr

inductive Diagnosis where
  | done | notDone | staleOrUnknown
  deriving DecidableEq, Repr

def report : Bool → Diagnosis
  | true => .done
  | false => .notDone

def live (H : Nat) (clock : Clock T) (epoch : Option T) : Bool :=
  epoch.any fun t => decide (clock.decode t < H)

/-- A replacement burst between the timeout and the next command may retain
the same generation displacement, advance within the window, or expire the
saved slot. `none` is a trusted expiry indication, not an arbitrary raw tag. -/
inductive AfterTimeout (window : Nat) (clock : Clock T) : Option T → Option T → Prop where
  | expired : AfterTimeout window clock epoch none
  | advance : clock.decode cur ≤ age → age < window →
      AfterTimeout window clock (some cur) (some (clock.encode age))

private def epochs (window : Nat) (clock : Clock T) : Option T → List (Option T)
  | none => [none]
  | some cur => none :: ((List.range window).filter (fun age => decide (clock.decode cur ≤ age))).map
      (some ∘ clock.encode)

private theorem mem_epochs (window : Nat) (clock : Clock T) (e e' : Option T) :
    e' ∈ epochs window clock e ↔ AfterTimeout window clock e e' := by
  constructor
  · intro h
    cases e with
    | none => obtain rfl := List.mem_singleton.mp h; exact .expired
    | some cur =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .expired
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        obtain ⟨bound,le⟩ := List.mem_filter.mp hi
        exact .advance (of_decide_eq_true le) (List.mem_range.mp bound)
  · intro h
    cases h with
    | expired => cases e <;> exact List.mem_cons_self
    | advance le lt => exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr lt,decide_eq_true le⟩,rfl⟩)

private def NextEpoch (window : Nat) (clock : Clock T) (epoch : Option T) :
    CrashComplete.Obs → Option T → Prop
  | .timeout, next => AfterTimeout window clock epoch next
  | _, next => next = epoch

private def epochRows (window : Nat) (clock : Clock T) (epoch : Option T) :
    CrashComplete.Obs → List (Option T)
  | .timeout => epochs window clock epoch
  | _ => [epoch]

private theorem mem_epochRows (window : Nat) (clock : Clock T) (epoch : Option T)
    (o : CrashComplete.Obs) (next : Option T) :
    next ∈ epochRows window clock epoch o ↔ NextEpoch window clock epoch o next := by
  cases o
  · exact List.mem_singleton
  · exact mem_epochs .. 
  · exact List.mem_singleton

/-- Both retry and readback are fenced at use. A stale command does not
enter the work source. After a conclusive reply the report is at that cut;
only timeout edges include an intervening replacement burst. -/
inductive Step (H D : Nat) (clock : Clock T) : State T → Command → Obs → State T → Prop where
  | current : live H clock e = true → CrashComplete.Step true w a o u →
      NextEpoch (H+D) clock e o e' →
      Step H D clock (.active e w) a (.crash o) (.active e' u)
  | stale : live H clock e = false → CrashComplete.Permitted w a →
      Step H D clock (.active e w) a .stale (.rejected w)

private def permitted : State T → Command → Prop
  | .active _ w, a => CrashComplete.Permitted w a
  | .rejected _, _ => False

private def truth (H : Nat) (clock : Clock T) : State T → Diagnosis → Prop
  | .active e w, .done => live H clock e = true ∧ CrashComplete.Truth w true
  | .active e w, .notDone => live H clock e = true ∧ CrashComplete.Truth w false
  | .rejected _, .staleOrUnknown => True
  | _, _ => False

def source (H D : Nat) (clock : Clock T) : TermSource (State T) Command Obs Diagnosis :=
  ⟨⟨Step H D clock,permitted⟩,truth H clock⟩

def table (H D : Nat) (clock : Clock T) : TermEnum (State T) Command Obs Diagnosis where
  successors
    | .active e w, a =>
      if live H clock e then
        ((CrashComplete.table true).successors w a).flatMap fun (o,u) =>
          (epochRows (H+D) clock e o).map fun next => (.crash o,.active next u)
      else if (CrashComplete.table true).permitted w a then [(.stale,.rejected w)]
      else []
    | .rejected _, _ => []
  permitted
    | .active _ w, a => (CrashComplete.table true).permitted w a
    | .rejected _, _ => false
  terminal
    | .active e w, .done => live H clock e && (CrashComplete.table true).terminal w true
    | .active e w, .notDone => live H clock e && (CrashComplete.table true).terminal w false
    | .rejected _, .staleOrUnknown => true
    | _, _ => false

private theorem localReady (w : CrashComplete.State) (a : Command) :
    (CrashComplete.table true).permitted w a = true ↔ CrashComplete.Permitted w a :=
  (CrashComplete.corresponds true).1.2 w a

private theorem localTruth (w : CrashComplete.State) (b : Bool) :
    (CrashComplete.table true).terminal w b = true ↔ CrashComplete.Truth w b :=
  (CrashComplete.corresponds true).2 w b

theorem corresponds (H D : Nat) (clock : Clock T) :
    TermCorresponds (source H D clock) (table H D clock) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s a o t
    change (o,t) ∈ (table H D clock).successors s a ↔ Step H D clock s a o t
    constructor
    · intro h
      cases s with
      | rejected => cases h
      | active e w =>
        cases hl : live H clock e with
        | true =>
          simp only [table,hl,ite_true] at h
          obtain ⟨⟨obs,w'⟩,hr,h⟩ := List.mem_flatMap.mp h
          obtain ⟨next,hn,h⟩ := List.mem_map.mp h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact .current hl ((CrashComplete.corresponds true).1.1 .. |>.mp hr)
            ((mem_epochRows ..).mp hn)
        | false =>
          simp only [table,hl,Bool.false_eq_true,ite_false] at h
          split at h
          · rename_i yes
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
            exact .stale hl ((localReady ..).mp yes)
          · cases h
    · intro h
      cases h with
      | current hl step next =>
        simp only [table,hl,ite_true]
        exact List.mem_flatMap.mpr ⟨_,(CrashComplete.corresponds true).1.1 .. |>.mpr step,
          List.mem_map.mpr ⟨_,(mem_epochRows ..).mpr next,rfl⟩⟩
      | stale hl ready => simp [table,hl,(localReady ..).mpr ready]
  · intro s a
    cases s <;> simp [source,table,permitted,localReady]
  · intro s d
    cases s <;> cases d <;> simp [source,table,truth,localTruth]

def states (r M : Nat) : List (State (Fin M)) :=
  (CrashComplete.states r).flatMap fun w =>
    .rejected w :: ((none :: (List.finRange M).map some).map fun e => .active e w)

private theorem mem_states (s : State (Fin M)) : s ∈ states r M ↔
    match s with | .active _ w | .rejected w => w ∈ CrashComplete.states r := by
  cases s with
  | rejected w => simp [states]
  | active e w => cases e <;> simp [states]

theorem closed (H D r : Nat) (req : Fin M) (menu : List Command) :
    ClosedStates (table H D (modular req)).toEnumeration (states r M) menu := by
  rintro s hs a _ ⟨o,t⟩ row
  have edge := (corresponds H D (modular req)).1.1 .. |>.mp row
  cases edge with
  | stale => exact (mem_states _).mpr ((mem_states _).mp hs)
  | current _ step _ =>
    exact (mem_states _).mpr (CrashComplete.closed true r [a] _ ((mem_states _).mp hs) a
      List.mem_cons_self (_,_) ((CrashComplete.corresponds true).1.1 .. |>.mpr step))

def project (req : Fin M) : State Nat → State (Fin M)
  | .active e w => .active (e.map (modular req).encode) w
  | .rejected w => .rejected w

def Within (window : Nat) : State Nat → Prop
  | .active (some age) _ => age < window
  | _ => True

private theorem live_projects (req : Fin M) (bound : H+D ≤ M)
    (valid : Within (H+D) (.active e w)) :
    live H (modular req) (e.map (modular req).encode) = live H logical e := by
  cases e with
  | none => rfl
  | some age =>
    change decide ((modular req).decode ((modular req).encode age) < H) = decide (age < H)
    rw [modular_exact req (Nat.lt_of_lt_of_le valid bound)]

private theorem projected_next (req : Fin M) (bound : H+D ≤ M)
    (valid : Within (H+D) (.active e w)) :
    (NextEpoch (H+D) logical e o e' →
      NextEpoch (H+D) (modular req) (e.map (modular req).encode) o
        (e'.map (modular req).encode) ∧ Within (H+D) (.active e' u)) ∧
    (∀ next, NextEpoch (H+D) (modular req) (e.map (modular req).encode) o next →
      ∃ target, NextEpoch (H+D) logical e o target ∧ Within (H+D) (.active target u) ∧
        target.map (modular req).encode = next) := by
  cases o with
  | reply | readback =>
    have valid' : Within (H+D) (.active e u) := by cases e <;> exact valid
    refine ⟨?_,fun next he => ⟨_,rfl,valid',he.symm⟩⟩
    intro he
    change e' = e at he
    subst e'
    exact ⟨rfl,valid'⟩
  | timeout =>
    constructor
    · intro h
      change AfterTimeout (H+D) logical e e' at h
      cases h with
      | expired => exact ⟨.expired,trivial⟩
      | advance le lt =>
        exact ⟨.advance (by rwa [modular_exact req (Nat.lt_of_lt_of_le valid bound)]) lt,lt⟩
    · intro next h
      change AfterTimeout (H+D) (modular req) (e.map (modular req).encode) next at h
      cases e with
      | none =>
        cases h
        exact ⟨none,.expired,trivial,rfl⟩
      | some age =>
        cases h with
        | expired => exact ⟨none,.expired,trivial,rfl⟩
        | advance le lt =>
          have he := modular_exact req (Nat.lt_of_lt_of_le valid bound)
          rw [he] at le
          exact ⟨some _,AfterTimeout.advance le lt,lt,rfl⟩

theorem paired_forth (req : Fin M) (bound : H+D ≤ M) (valid : Within (H+D) s)
    (edge : Step H D logical s a o t) :
    Step H D (modular req) (project req s) a o (project req t) ∧ Within (H+D) t := by
  cases edge with
  | stale h ready =>
    exact ⟨.stale ((live_projects req bound valid).trans h) ready,trivial⟩
  | current h step next =>
    obtain ⟨he,v⟩ := (projected_next req bound valid).1 next
    exact ⟨.current ((live_projects req bound valid).trans h) step he,v⟩

theorem paired_back (req : Fin M) (bound : H+D ≤ M) (valid : Within (H+D) s)
    (edge : Step H D (modular req) (project req s) a o t) :
    ∃ u, Step H D logical s a o u ∧ Within (H+D) u ∧ project req u = t := by
  cases s with
  | rejected => cases edge
  | active e w =>
    have liveEq := live_projects req bound valid
    cases edge with
    | stale h ready => exact ⟨_,.stale (liveEq.symm.trans h) ready,trivial,rfl⟩
    | current h step next =>
      obtain ⟨target,hn,v,eq⟩ := (projected_next (e' := e) req bound valid).2 _ next
      exact ⟨_,.current (liveEq.symm.trans h) step hn,v,by simp [project,eq]⟩

theorem permission_projects (req : Fin M) (s : State Nat) (a : Command) :
    (source H D (modular req)).permitted (project req s) a ↔
      (source H D logical).permitted s a := by
  cases s <;> exact Iff.rfl

theorem truth_projects (req : Fin M) (bound : H+D ≤ M) (valid : Within (H+D) s) (d : Diagnosis) :
    (source H D (modular req)).terminal (project req s) d ↔ (source H D logical).terminal s d := by
  cases s with
  | rejected => cases d <;> exact Iff.rfl
  | active e w =>
    cases d <;> simp [source,project,truth,live_projects req bound valid]

theorem progress_lifts (req : Fin M) (bound : H+D ≤ M) (valid : Within (H+D) s)
    {ctl : Moore (Action Command Diagnosis) Obs K}
    (h : ReachesStop (source H D (modular req)) ctl k (project req s) q) :
    ReachesStop (source H D logical) ctl k s q := by
  generalize eq : project req s = t at h
  induction h generalizing s with
  | stop hm ht => exact .stop hm ((truth_projects req bound valid _).mp (eq.symm ▸ ht))
  | @cont _ t _ a hm ready _ ih =>
    subst t
    obtain ⟨permitted,o,u,edge⟩ := ready
    obtain ⟨x,hx,_,_⟩ := paired_back req bound valid edge
    refine .cont hm ⟨(permission_projects req s a).mp permitted,o,x,hx⟩ ?_
    intro o y edge
    have ⟨step,v⟩ := paired_forth req bound valid edge
    exact ih o (project req y) step v rfl

theorem stale_preserves_cut (hl : live H clock e = false) (ready : CrashComplete.Permitted w a) :
    Step H D clock (.active e w) a .stale (.rejected w) ∧
      ∀ o t, Step H D clock (.active e w) a o t → o = .stale ∧ t = .rejected w := by
  refine ⟨.stale hl ready,?_⟩
  intro _ _ edge
  cases edge with
  | stale => exact ⟨rfl,rfl⟩
  | current h => rw [hl] at h; cases h

theorem replacement_between (hl : live H clock (some cur) = true)
    (older : clock.decode cur ≤ age) (within : age < H+D) :
    Step H D clock (.active (some cur) (.waiting (r+1) w)) .retry (.crash .timeout)
      (.active (some (clock.encode age)) (.waiting r w)) :=
  .current hl .pre (.advance older within)

theorem replacement_crosses_fence (req : Fin M) (bound : H+D ≤ M)
    (hl : live H (modular req) (some cur) = true) (older : (modular req).decode cur ≤ age)
    (stale : H ≤ age) (within : age < H+D) :
    Step H D (modular req) (.active (some cur) (.waiting (r+1) w)) .retry (.crash .timeout)
      (.active (some ((modular req).encode age)) (.waiting r w)) ∧
    Step H D (modular req) (.active (some ((modular req).encode age)) (.waiting r w))
      .readback .stale (.rejected (.waiting r w)) := by
  refine ⟨replacement_between hl older within,.stale ?_ ?_⟩
  · simp [live,modular_exact req (within.trans_le bound),Nat.not_lt_of_ge stale]
  · cases r <;> trivial

def earlyController : Moore (Action Command Diagnosis) Obs (Option Diagnosis) where
  move
    | none => .cont .readback
    | some d => .stop d
  update q
    | .stale => some .staleOrUnknown
    | .crash (.readback b) => some (report b)
    | _ => q

theorem live_readback (hl : live H clock e = true) (r : Nat) (b : Bool) :
    Step H D clock (.active e (.waiting r (CrashComplete.clean b))) .readback (.crash (.readback b))
      (.active e (.settled (CrashComplete.clean b))) :=
  .current hl .read rfl

theorem reachesStop (H D : Nat) (clock : Clock T) (e : Option T) (r : Nat) (b : Bool) :
    ReachesStop (source H D clock) earlyController 1
      (.active e (.waiting r (CrashComplete.clean b))) none := by
  have ready : CrashComplete.Permitted (.waiting r (CrashComplete.clean b)) .readback := by
    cases r <;> trivial
  refine .cont rfl ⟨ready,?_⟩ ?_
  · cases hl : live H clock e
    · exact ⟨_,_,Step.stale hl ready⟩
    · exact ⟨_,_,live_readback hl r b⟩
  · intro o t step
    change Step H D clock _ .readback o t at step
    cases step with
    | stale => exact .stop rfl trivial
    | current hl step eq =>
      cases step
      cases eq
      cases b <;> exact .stop rfl ⟨hl,rfl,rfl⟩

theorem only_report_at_stale {ctl : Moore (Action Command Diagnosis) Obs K}
    (safe : TerminalSafe (source H D clock) ctl 0 (.rejected w) q) :
    ctl.move q = .stop .staleOrUnknown := by
  have h := safe _ _ (.here 0 _ _)
  cases hm : ctl.move q with
  | cont a => rw [hm] at h; exact False.elim h.1
  | stop d => rw [hm] at h; cases d <;> first | exact False.elim h | rfl

theorem only_report_after_readback {ctl : Moore (Action Command Diagnosis) Obs K}
    (safe : TerminalSafe (source H D clock) ctl 1 (.active e (.waiting r (CrashComplete.clean b))) q)
    (move : ctl.move q = .cont .readback) (hl : live H clock e = true) :
    ctl.move (ctl.update q (.crash (.readback b))) = .stop (report b) := by
  have h := safe _ _ (.next move (live_readback hl r b) (.here 0 _ _))
  cases hm : ctl.move (ctl.update q (.crash (.readback b))) with
  | cont a => rw [hm] at h; cases a <;> exact False.elim h.1
  | stop d =>
    rw [hm] at h
    cases b <;> cases d <;> simp [source,truth,CrashComplete.Truth,CrashComplete.clean,report] at h ⊢

theorem stale_forces_unknown {ctl : Moore (Action Command Diagnosis) Obs K}
    (hl : live H clock e = false)
    (run : ReachesStop (source H D clock) ctl k (.active e (.waiting r w)) q) :
    ctl.move (ctl.update q .stale) = .stop .staleOrUnknown := by
  cases run with
  | stop _ h => cases ‹Diagnosis› <;> simp [source,truth,CrashComplete.Truth] at h
  | cont _ ready next =>
    exact only_report_at_stale (reachesStop_terminalSafe (next .stale _ (.stale hl ready.1)) 0)

/-- A live retry can time out and lose authority before the next command.
Even an unbounded-memory controller then necessarily reports inconclusively
on the expiry branch, if it guarantees a truthful stop. -/
theorem retry_can_force_unknown {ctl : Moore (Action Command Diagnosis) Obs K}
    (hl : live H clock e = true) (move : ctl.move q = .cont .retry)
    (run : ReachesStop (source H D clock) ctl k (.active e (.waiting (r+1) w)) q) :
    ctl.move (ctl.update (ctl.update q (.crash .timeout)) .stale) = .stop .staleOrUnknown := by
  cases run with
  | stop stop _ => rw [move] at stop; cases stop
  | cont hm _ next =>
    have cmd := Action.cont.inj (hm.symm.trans move)
    cases cmd
    exact stale_forces_unknown rfl (next _ _ (.current hl .pre .expired))

theorem definite_after_readback_iff (H D : Nat) (clock : Clock T) (e : Option T)
    (r : Nat) (b : Bool) (d : Diagnosis) (definite : d ≠ .staleOrUnknown) :
    (∃ o t, Step H D clock (.active e (.waiting r (CrashComplete.clean b))) .readback o t ∧
      (source H D clock).terminal t d) ↔ live H clock e = true ∧ d = report b := by
  constructor
  · rintro ⟨o,t,edge,truthful⟩
    cases edge with
    | stale => cases d <;> simp_all [source,truth]
    | current hl step eq =>
      cases step
      cases eq
      cases b <;> cases d <;> simp_all [source,truth,CrashComplete.Truth,CrashComplete.clean,report]
  · rintro ⟨hl,rfl⟩
    exact ⟨_,_,live_readback hl r b,by cases b <;> exact ⟨hl,rfl,rfl⟩⟩

abbrev RetryMode (r : Nat) := Fin (r+1) ⊕ Diagnosis

def retryController (r : Nat) : Moore (Action Command Diagnosis) Obs (RetryMode r) where
  move
    | .inl i => if i.val = 0 then .cont .readback else .cont .retry
    | .inr d => .stop d
  update q o := match o with
    | .stale => .inr .staleOrUnknown
    | .crash .reply => .inr .done
    | .crash (.readback b) => .inr (report b)
    | .crash .timeout => match q with
      | .inl i => .inl ⟨i.val-1,(Nat.sub_le ..).trans_lt i.isLt⟩
      | .inr d => .inr d

theorem retry_reachesStop (H D : Nat) (clock : Clock T) (r : Nat) (i : Fin (r+1))
    (e : Option T) (b : Bool) :
    ReachesStop (source H D clock) (retryController r) (i.val+1)
      (.active e (.waiting i.val (CrashComplete.clean b))) (.inl i) := by
  obtain ⟨n,hn⟩ := i
  induction n generalizing b e with
  | zero =>
    refine .cont rfl ⟨trivial,?_⟩ ?_
    · cases hl : live H clock e
      · exact ⟨_,_,Step.stale hl trivial⟩
      · exact ⟨_,_,live_readback hl 0 b⟩
    · intro o t edge
      change Step H D clock _ .readback o t at edge
      cases edge with
      | stale => exact .stop rfl trivial
      | current hl step eq =>
        cases step
        cases eq
        cases b <;> exact .stop rfl ⟨hl,rfl,rfl⟩
  | succ n ih =>
    refine .cont rfl ⟨trivial,?_⟩ ?_
    · cases hl : live H clock e
      · exact ⟨_,_,Step.stale hl trivial⟩
      · exact ⟨_,_,Step.current hl .pre .expired⟩
    · intro o t edge
      change Step H D clock _ .retry o t at edge
      cases edge with
      | stale => exact .stop rfl trivial
      | current hl step eq =>
        have clean : CrashComplete.applyEffect true (CrashComplete.clean b) = CrashComplete.clean true :=
          by cases b <;> rfl
        cases step with
        | pre => exact ih _ b (Nat.lt_trans (Nat.lt_succ_self _) hn)
        | post =>
          rw [clean]
          exact ih _ true (Nat.lt_trans (Nat.lt_succ_self _) hn)
        | reply =>
          cases eq
          rw [clean]
          exact .stop rfl ⟨hl,rfl,rfl⟩

end SourceOracle.Contracts.CrashFence
